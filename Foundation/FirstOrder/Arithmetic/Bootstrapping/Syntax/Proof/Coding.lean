module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Typed
public import Foundation.FirstOrder.LK.Basic

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped FFL.FirstOrder.Arithmetic.IsMultiset

namespace FFL.FirstOrder

open Arithmetic Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.DecidableEq] [L.Encodable] [L.LORDefinable]

variable {T : Theory L} [T.Δ₁]

private lemma mem_sum_exp_iff {α : Type*} [DecidableEq α] {s : Finset α} {f : α → V}
    (hf : Function.Injective f) {p : V} :
    p ∈ ∑ a ∈ s, Exp.exp (f a) ↔ ∃ a ∈ s, p = f a := by
  induction s using Finset.induction generalizing p with
  | empty => simp [← emptyset_def]
  | @insert a s ha ih =>
    have hnot : f a ∉ ∑ b ∈ s, Exp.exp (f b) := by
      intro h
      obtain ⟨b, hb, hfab⟩ := ih.mp h
      exact ha (hf hfab ▸ hb)
    have hsum : Exp.exp (f a) + ∑ b ∈ s, Exp.exp (f b) = insert (f a) (∑ b ∈ s, Exp.exp (f b)) := by
      simp [insert_eq, bitInsert, hnot, add_comm]
    rw [Finset.sum_insert ha, hsum, mem_bitInsert_iff, ih]
    simp

/-! ### Coding of $\mathbf{LK}$ sequents (multisets of formulas) -/

namespace LK.Sequent

variable (V)

noncomputable def quote (Γ : LK.Sequent L) : V :=
  ∑ φ ∈ Γ.toFinset, Exp.exp ⟪(⌜φ⌝ : V), (Γ.count φ : V)⟫

noncomputable instance : GödelQuote (LK.Sequent L) V := ⟨quote V⟩

lemma quote_def (Γ : LK.Sequent L) :
    (⌜Γ⌝ : V) = ∑ φ ∈ Γ.toFinset, Exp.exp ⟪(⌜φ⌝ : V), (Γ.count φ : V)⟫ := rfl

variable {V}

lemma mem_quote_iff {Γ : LK.Sequent L} {p : V} :
    p ∈ (⌜Γ⌝ : V) ↔ ∃ φ ∈ Γ, p = ⟪(⌜φ⌝ : V), (Γ.count φ : V)⟫ := by
  have hinj : Function.Injective fun φ : Proposition L ↦ ⟪(⌜φ⌝ : V), (Γ.count φ : V)⟫ :=
    fun φ ψ h ↦ Semiformula.quote_inj_iff.mp (pair_ext_iff.mp h).1
  simpa [quote_def] using mem_sum_exp_iff (s := Γ.toFinset) hinj (p := p)

lemma pair_mem_quote_iff {Γ : LK.Sequent L} {x c : V} :
    ⟪x, c⟫ ∈ (⌜Γ⌝ : V) ↔ ∃ φ ∈ Γ, x = ⌜φ⌝ ∧ c = (Γ.count φ : V) := by
  simp only [mem_quote_iff, pair_ext_iff]

lemma mem_domain_quote_iff {Γ : LK.Sequent L} {x : V} :
    x ∈ domain (⌜Γ⌝ : V) ↔ ∃ φ ∈ Γ, x = ⌜φ⌝ := by
  simp only [mem_domain_iff, pair_mem_quote_iff]
  exact ⟨fun ⟨_, φ, hφ, hx, _⟩ ↦ ⟨φ, hφ, hx⟩, fun ⟨φ, hφ, hx⟩ ↦ ⟨_, φ, hφ, hx, rfl⟩⟩

@[simp] lemma quote_mem_domain_quote_iff {Γ : LK.Sequent L} {φ : Proposition L} :
    (⌜φ⌝ : V) ∈ domain (⌜Γ⌝ : V) ↔ φ ∈ Γ := by
  simp [mem_domain_quote_iff]

@[simp] lemma quote_isMultiset (Γ : LK.Sequent L) : IsMultiset (⌜Γ⌝ : V) := by
  refine ⟨fun x hx ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨φ, hφ, rfl⟩ := mem_domain_quote_iff.mp hx
    refine ExistsUnique.intro (Γ.count φ : V) (pair_mem_quote_iff.mpr ⟨φ, hφ, rfl, rfl⟩)
      fun c hc ↦ ?_
    obtain ⟨ψ, _, hψ, rfl⟩ := pair_mem_quote_iff.mp hc
    rcases Semiformula.quote_inj_iff.mp hψ with rfl
    rfl
  · obtain ⟨x, hx⟩ := mem_range_iff.mp hz
    obtain ⟨φ, hφ, _, hzero⟩ := pair_mem_quote_iff.mp hx
    have hpos : 0 < Γ.count φ := Multiset.count_pos.mpr hφ
    have h0 : Γ.count φ = 0 := by simpa using hzero.symm
    omega

@[simp] lemma count_quote (Γ : LK.Sequent L) (φ : Proposition L) :
    IsMultiset.count (⌜Γ⌝ : V) ⌜φ⌝ = (Γ.count φ : V) := by
  by_cases hφ : φ ∈ Γ
  · exact (quote_isMultiset Γ).1.zget_eq_of_mem (pair_mem_quote_iff.mpr ⟨φ, hφ, rfl, rfl⟩)
  · have hndom : (⌜φ⌝ : V) ∉ domain (⌜Γ⌝ : V) := by simp [hφ]
    simp [IsMultiset.count, IsMapping.zget_prop_not (Or.inr hndom), Multiset.count_eq_zero.mpr hφ]

lemma count_quote_of_not_mem {Γ : LK.Sequent L} {x : V} (hx : ∀ φ ∈ Γ, x ≠ ⌜φ⌝) :
    IsMultiset.count (⌜Γ⌝ : V) x = 0 := by
  have hndom : x ∉ domain (⌜Γ⌝ : V) := by
    intro h; obtain ⟨φ, hφ, rfl⟩ := mem_domain_quote_iff.mp h; exact hx φ hφ rfl
  exact IsMapping.zget_prop_not (Or.inr hndom)

@[simp] lemma quote_zero : (⌜(0 : LK.Sequent L)⌝ : V) = ∅ := by
  simp [quote_def, emptyset_def]

@[simp] lemma quote_singleton (φ : Proposition L) :
    (⌜(⦃φ⦄ : LK.Sequent L)⌝ : V) = ⦃(⌜φ⌝ : V)⦄ₘ := by
  apply IsMultiset.ext (quote_isMultiset _) (IsMultiset.singleton_isMultiset _)
  intro x
  by_cases hx : x = ⌜φ⌝
  · subst hx; simp [Multiset.atom_eq_singleton]
  · rw [count_quote_of_not_mem (fun ψ hψ ↦ by
        rcases Multiset.mem_singleton.mp hψ with rfl; exact hx),
      IsMultiset.count_singleton]
    simp [hx]

@[simp] lemma quote_add (Γ Δ : LK.Sequent L) : (⌜Γ + Δ⌝ : V) = ⌜Γ⌝ +ₘ ⌜Δ⌝ := by
  apply IsMultiset.ext (quote_isMultiset _)
    (IsMultiset.union_isMultiset (quote_isMultiset Γ) (quote_isMultiset Δ))
  intro x
  by_cases hx : ∃ φ ∈ Γ + Δ, x = ⌜φ⌝
  · obtain ⟨φ, _, rfl⟩ := hx
    simp [Multiset.count_add]
  · push Not at hx
    rw [count_quote_of_not_mem hx, IsMultiset.count_union,
      count_quote_of_not_mem (fun φ hφ ↦ hx φ (Multiset.mem_add.mpr (Or.inl hφ))),
      count_quote_of_not_mem (fun φ hφ ↦ hx φ (Multiset.mem_add.mpr (Or.inr hφ))),
      add_zero]

lemma quote_inj {Γ Δ : LK.Sequent L} (h : (⌜Γ⌝ : V) = ⌜Δ⌝) : Γ = Δ := by
  ext φ
  have hc : (Γ.count φ : V) = (Δ.count φ : V) := by
    rw [← count_quote (V := V) Γ φ, h, count_quote (V := V) Δ φ]
  exact Nat.cast_inj.mp hc

@[simp] lemma quote_isFormulaMultiset (Γ : LK.Sequent L) : IsFormulaMultiset L (⌜Γ⌝ : V) := by
  refine ⟨quote_isMultiset Γ, fun x hx ↦ ?_⟩
  obtain ⟨φ, _, rfl⟩ := mem_domain_quote_iff.mp hx
  simp

omit [L.DecidableEq] in
private lemma shift_injective : Function.Injective (fun φ : Proposition L ↦ Rewriting.shift φ) := by
  intro φ ψ h
  have : (⌜Rewriting.shift φ⌝ : ℕ) = ⌜Rewriting.shift ψ⌝ := congrArg (fun χ ↦ (⌜χ⌝ : ℕ)) h
  rw [Semiformula.quote_shift, Semiformula.quote_shift] at this
  exact Semiformula.quote_inj_iff.mp
    (Bootstrapping.shift_inj (Semiformula.quote_isSemiformula₀ φ).isUFormula
      (Semiformula.quote_isSemiformula₀ ψ).isUFormula this)

omit [L.DecidableEq] [L.Encodable] [L.LORDefinable] in
private lemma neg_injective : Function.Injective (fun φ : Proposition L ↦ ∼φ) :=
  fun φ ψ h ↦ by simpa using congrArg (∼·) h

@[simp] lemma multisetShift_quote (Γ : LK.Sequent L) :
    multisetShift L (⌜Γ⌝ : V) = ⌜Γ⁺⌝ := by
  apply mem_ext
  intro q
  simp only [multisetShift, IsMultiset.mem_injMap_iff, mem_quote_iff]
  constructor
  · rintro ⟨p, ⟨φ, hφ, rfl⟩, rfl⟩
    refine ⟨Rewriting.shift φ, Multiset.mem_map_of_mem _ hφ, ?_⟩
    simp [Rewriting.shifts, Multiset.count_map_eq_count' _ Γ shift_injective,
      Semiformula.quote_shift]
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp hψ
    refine ⟨⟪(⌜φ⌝ : V), (Γ.count φ : V)⟫, ⟨φ, hφ, rfl⟩, ?_⟩
    simp [Rewriting.shifts, Multiset.count_map_eq_count' _ Γ shift_injective,
      Semiformula.quote_shift]

@[simp] lemma multisetNeg_quote (Γ : LK.Sequent L) :
    multisetNeg L (⌜Γ⌝ : V) = ⌜∼Γ⌝ := by
  apply mem_ext
  intro q
  simp only [multisetNeg, IsMultiset.mem_injMap_iff, mem_quote_iff]
  constructor
  · rintro ⟨p, ⟨φ, hφ, rfl⟩, rfl⟩
    refine ⟨∼φ, Multiset.mem_map_of_mem _ hφ, ?_⟩
    simp [Multiset.tilde_def, Multiset.count_map_eq_count' _ Γ neg_injective,
      Semiformula.quote_def]
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp hψ
    refine ⟨⟪(⌜φ⌝ : V), (Γ.count φ : V)⟫, ⟨φ, hφ, rfl⟩, ?_⟩
    simp [Multiset.tilde_def, Multiset.count_map_eq_count' _ Γ neg_injective,
      Semiformula.quote_def]

lemma coe_quote_eq (Γ : LK.Sequent L) : (↑(⌜Γ⌝ : ℕ) : V) = ⌜Γ⌝ := by
  induction Γ using Multiset.induction with
  | empty => simp [quote_zero]
  | cons φ Γ ih =>
    rw [← Multiset.add_atom_eq_cons, quote_add, quote_add, IsMultiset.union_absolute, ih,
      quote_singleton, quote_singleton, IsMultiset.singleton_absolute,
      Semiformula.coe_quote_eq_quote]

noncomputable instance : GödelQuote (LK.Sequent L) (Bootstrapping.Sequent V L) :=
  ⟨fun Γ ↦ ⟨⌜Γ⌝, quote_isFormulaMultiset Γ⟩⟩

@[simp] lemma typed_quote_val (Γ : LK.Sequent L) :
    (⌜Γ⌝ : Bootstrapping.Sequent V L).val = ⌜Γ⌝ := rfl

@[simp] lemma typed_quote_zero : (⌜(0 : LK.Sequent L)⌝ : Bootstrapping.Sequent V L) = 0 :=
  Bootstrapping.Sequent.ext' quote_zero

@[simp] lemma typed_quote_singleton (φ : Proposition L) :
    (⌜(⦃φ⦄ : LK.Sequent L)⌝ : Bootstrapping.Sequent V L) = {⌜φ⌝} :=
  Bootstrapping.Sequent.ext' (by simp [Semiformula.quote_def])

@[simp] lemma typed_quote_add (Γ Δ : LK.Sequent L) :
    (⌜Γ + Δ⌝ : Bootstrapping.Sequent V L) = ⌜Γ⌝ + ⌜Δ⌝ :=
  Bootstrapping.Sequent.ext' (quote_add Γ Δ)

@[simp] lemma typed_quote_shift (Γ : LK.Sequent L) :
    (⌜Γ⁺⌝ : Bootstrapping.Sequent V L) = (⌜Γ⌝ : Bootstrapping.Sequent V L).shift :=
  Bootstrapping.Sequent.ext' (multisetShift_quote Γ).symm

@[simp] lemma typed_quote_neg (Γ : LK.Sequent L) :
    (⌜∼Γ⌝ : Bootstrapping.Sequent V L) = (⌜Γ⌝ : Bootstrapping.Sequent V L).neg :=
  Bootstrapping.Sequent.ext' (multisetNeg_quote Γ).symm

lemma typed_quote_inj {Γ Δ : LK.Sequent L}
    (h : (⌜Γ⌝ : Bootstrapping.Sequent V L) = ⌜Δ⌝) : Γ = Δ :=
  quote_inj (congrArg Bootstrapping.Sequent.val h)

end LK.Sequent

/-! ### Coding of axiom multisets (`Multiset (Sentence L)`) -/

section sentenceMultiset

variable (V)

noncomputable instance : GödelQuote (Multiset (Sentence L)) V :=
  ⟨fun A ↦ (⌜LK.Sequent.embed A⌝ : V)⟩

lemma quote_sentenceMultiset_def (A : Multiset (Sentence L)) :
    (⌜A⌝ : V) = ⌜LK.Sequent.embed A⌝ := rfl

variable {V}

@[simp] lemma quote_sentenceMultiset_zero : (⌜(0 : Multiset (Sentence L))⌝ : V) = ∅ := by
  simp [quote_sentenceMultiset_def]

@[simp] lemma quote_sentenceMultiset_singleton (σ : Sentence L) :
    (⌜(⦃σ⦄ : Multiset (Sentence L))⌝ : V) = ⦃(⌜σ⌝ : V)⦄ₘ := by
  simp [quote_sentenceMultiset_def, Sentence.quote_def]

@[simp] lemma quote_sentenceMultiset_add (A B : Multiset (Sentence L)) :
    (⌜A + B⌝ : V) = ⌜A⌝ +ₘ ⌜B⌝ := by
  simp [quote_sentenceMultiset_def]

lemma coe_quote_sentenceMultiset_eq (A : Multiset (Sentence L)) :
    (↑(⌜A⌝ : ℕ) : V) = ⌜A⌝ :=
  LK.Sequent.coe_quote_eq (LK.Sequent.embed A)

omit [L.DecidableEq] in
lemma Sentence.quote_isSentence (σ : Sentence L) : IsSentence L (⌜σ⌝ : V) := by
  refine ⟨Sentence.quote_isSemiformula₀ σ, ?_⟩
  rw [Sentence.quote_def, ← Semiformula.quote_shift]
  simp

lemma quote_sentenceMultiset_isAxiomMultiset {A : Multiset (Sentence L)}
    (hA : ∀ σ ∈ A, σ ∈ T) : IsAxiomMultiset T (⌜A⌝ : V) := by
  refine ⟨⟨LK.Sequent.quote_isMultiset _, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨φ, hφ, rfl⟩ := LK.Sequent.mem_domain_quote_iff.mp hx
    obtain ⟨σ, _, rfl⟩ := Multiset.mem_map.mp hφ
    exact Sentence.quote_isSentence σ
  · obtain ⟨φ, hφ, rfl⟩ := LK.Sequent.mem_domain_quote_iff.mp hx
    obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.mp hφ
    exact Δ₁Class.mem_iff.mpr (hA σ hσ)

lemma isFormulaMultiset_sound {s : ℕ} (hs : IsFormulaMultiset L s) :
    ∃ Γ : LK.Sequent L, ⌜Γ⌝ = s := by
  have hdec : ∀ x : ℕ, ∃ φ : Proposition L, x ∈ domain s → ⌜φ⌝ = x := by
    intro x
    by_cases hx : x ∈ domain s
    · simpa [hx] using (hs.2 x hx).sound
    · simp [hx]
  choose ps hps using hdec
  let D : Finset ℕ := (domain s).bitIndices.toFinset
  let Γ : LK.Sequent L := ∑ x ∈ D, Multiset.replicate (IsMultiset.count s x) (ps x)
  have hD : ∀ x : ℕ, x ∈ D ↔ x ∈ domain s := fun x ↦ by
    simp [D, mem_iff_mem_bitIndices, Nat.mem_bitIndices]
  refine ⟨Γ, ?_⟩
  apply IsMultiset.ext (LK.Sequent.quote_isMultiset Γ) hs.1
  intro y
  by_cases hy : y ∈ domain s
  · have hpy : ⌜ps y⌝ = y := hps y hy
    conv_lhs => rw [← hpy]
    rw [LK.Sequent.count_quote]
    have hcount : Γ.count (ps y) = IsMultiset.count s y := by
      simp only [Γ, Multiset.count_sum', Multiset.count_replicate]
      rw [Finset.sum_eq_single y]
      · simp
      · intro x hx hxy
        have hne : ps x ≠ ps y := fun h ↦ hxy (by
          rw [← hps x ((hD x).mp hx), h, hpy])
        simp [hne]
      · intro hyD; exact absurd ((hD y).mpr hy) hyD
    simpa using hcount
  · have hnot : ∀ φ ∈ Γ, y ≠ ⌜φ⌝ := by
      intro φ hφ hyeq
      obtain ⟨x, hxD, hφx⟩ := Multiset.mem_sum.mp hφ
      have hx : x ∈ domain s := (hD x).mp hxD
      have hφeq : φ = ps x := Multiset.eq_of_mem_replicate hφx
      have hxy : y = x := by rw [hyeq, hφeq, hps x hx]
      exact hy (hxy ▸ hx)
    rw [LK.Sequent.count_quote_of_not_mem hnot]
    simp [IsMultiset.count, IsMapping.zget_prop_not (Or.inr hy)]

lemma isAxiomMultiset_sound {a : ℕ} (ha : IsAxiomMultiset T a) :
    ∃ A : Multiset (Sentence L), (∀ σ ∈ A, σ ∈ T) ∧ ⌜A⌝ = a := by
  obtain ⟨Γ, hΓ⟩ := isFormulaMultiset_sound ha.isFormulaMultiset
  have hmem : ∀ φ ∈ Γ, ∃ σ ∈ T, (σ : Proposition L) = φ := by
    intro φ hφ
    have hx : (⌜φ⌝ : ℕ) ∈ domain a := by
      rw [← hΓ]; exact LK.Sequent.quote_mem_domain_quote_iff.mpr hφ
    obtain ⟨σ, hσT, hφσ⟩ := Δ₁Class.mem_iff_s.mp (ha.2 ⌜φ⌝ hx)
    exact ⟨σ, hσT, hφσ.symm⟩
  have hdec : ∀ φ : Proposition L, ∃ σ : Sentence L, φ ∈ Γ → σ ∈ T ∧ (σ : Proposition L) = φ := by
    intro φ
    by_cases hφ : φ ∈ Γ
    · obtain ⟨σ, hσT, hφσ⟩ := hmem φ hφ; exact ⟨σ, fun _ ↦ ⟨hσT, hφσ⟩⟩
    · exact ⟨⊤, fun h ↦ absurd h hφ⟩
  choose f hf using hdec
  let A : Multiset (Sentence L) := Γ.map f
  refine ⟨A, fun σ hσ ↦ ?_, ?_⟩
  · obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp hσ
    exact (hf φ hφ).1
  · have hemb : LK.Sequent.embed A = Γ := by
      simp only [LK.Sequent.embed, A, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' Γ]
      exact Multiset.map_congr rfl fun φ hφ ↦ (hf φ hφ).2
    simpa [quote_sentenceMultiset_def, hemb] using hΓ

end sentenceMultiset

/-! ### Coding of $\mathbf{LK}$ derivations -/

namespace LK.Derivation

variable (V)

noncomputable def typedQuote {Γ : LK.Sequent L} :
    ⊢ᴸᴷ¹ Γ → TDerivation (⌜Γ⌝ : Bootstrapping.Sequent V L)
  | identity r v =>
      (TDerivation.identity r (fun i ↦ ⌜v i⌝)).cast (by simp [Semiformula.typed_quote_rel,
        Semiformula.typed_quote_nrel])
  | cut (Γ := Γ) (Δ := Δ) (φ := φ) d₁ d₂ =>
      (TDerivation.cut (Γ := ⌜Γ⌝) (Δ := ⌜Δ⌝) (φ := ⌜φ⌝) (d₁.typedQuote.cast (by simp))
        (d₂.typedQuote.cast (by simp))).cast (by simp)
  | contraction (Γ := Γ) (φ := φ) d =>
      (TDerivation.contraction (Γ := ⌜Γ⌝) (φ := ⌜φ⌝)
        (d.typedQuote.cast (by simp [Bootstrapping.Sequent.add_assoc]))).cast
        (by simp)
  | weakening (Γ := Γ) (φ := φ) d =>
      (TDerivation.weakening (Γ := ⌜Γ⌝) ⌜φ⌝ d.typedQuote).cast (by simp)
  | verum => TDerivation.verum.cast (by simp)
  | or (Γ := Γ) (φ := φ) (ψ := ψ) d =>
      (TDerivation.or (Γ := ⌜Γ⌝) (φ := ⌜φ⌝) (ψ := ⌜ψ⌝)
        (d.typedQuote.cast (by simp [Bootstrapping.Sequent.add_assoc]))).cast
        (by simp)
  | and (Γ := Γ) (φ := φ) (ψ := ψ) dp dq =>
      (TDerivation.and (Γ := ⌜Γ⌝) (φ := ⌜φ⌝) (ψ := ⌜ψ⌝)
        (dp.typedQuote.cast (by simp)) (dq.typedQuote.cast (by simp))).cast (by simp)
  | all (Γ := Γ) (φ := φ) d =>
      (TDerivation.all (Γ := ⌜Γ⌝) (φ := ⌜φ⌝) (d.typedQuote.cast (by simp))).cast (by simp)
  | exs (Γ := Γ) (φ := φ) (t := t) d =>
      (TDerivation.exs (Γ := ⌜Γ⌝) (φ := ⌜φ⌝) ⌜t⌝
        (d.typedQuote.cast (by simp [Matrix.constant_eq_singleton]))).cast (by simp)

noncomputable instance (Γ : LK.Sequent L) :
    GödelQuote (⊢ᴸᴷ¹ Γ) (TDerivation (⌜Γ⌝ : Bootstrapping.Sequent V L)) := ⟨typedQuote V⟩

noncomputable instance (Γ : LK.Sequent L) : GödelQuote (⊢ᴸᴷ¹ Γ) V :=
  ⟨fun d ↦ (typedQuote V d).val⟩

variable {V}

lemma quote_def {Γ : LK.Sequent L} (d : ⊢ᴸᴷ¹ Γ) : (⌜d⌝ : V) = (typedQuote V d).val := rfl

@[simp] lemma quote_cast {Γ Δ : LK.Sequent L} (d : ⊢ᴸᴷ¹ Γ) (h : Γ = Δ) :
    (⌜LK.Derivation.cast d h⌝ : V) = ⌜d⌝ := by subst h; rfl

section quote_simps

attribute [local simp] Semiformula.quote_def Semiterm.quote_def

variable {Γ Δ : LK.Sequent L} {φ ψ : Proposition L}

lemma quote_identity {k : ℕ} (r : L.Rel k) (v : Fin k → SyntacticTerm L) :
    (⌜identity r v⌝ : V) =
      idRule ↑k ⌜r⌝ (SemitermVec.val (fun i ↦ (⌜v i⌝ : Bootstrapping.Term V L))) := by
  simp [quote_def, typedQuote]

lemma quote_cut (d₁ : ⊢ᴸᴷ¹ Γ + ⦃φ⦄) (d₂ : ⊢ᴸᴷ¹ Δ + ⦃∼φ⦄) :
    (⌜cut d₁ d₂⌝ : V) = cutRule ⌜Γ⌝ ⌜Δ⌝ ⌜φ⌝ ⌜d₁⌝ ⌜d₂⌝ := by
  simp [quote_def, typedQuote]

lemma quote_contraction (d : ⊢ᴸᴷ¹ Γ + ⦃φ, φ⦄) :
    (⌜contraction d⌝ : V) = contractionRule ⌜Γ⌝ ⌜φ⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_weakening (d : ⊢ᴸᴷ¹ Γ) :
    (⌜weakening (φ := φ) d⌝ : V) = wkRule ⌜Γ⌝ ⌜φ⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_verum : (⌜(verum : ⊢ᴸᴷ¹ (⦃⊤⦄ : LK.Sequent L))⌝ : V) = verumRule := by
  simp [quote_def, typedQuote]

lemma quote_or (d : ⊢ᴸᴷ¹ Γ + ⦃φ, ψ⦄) :
    (⌜or d⌝ : V) = orRule ⌜Γ⌝ ⌜φ⌝ ⌜ψ⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_and (dp : ⊢ᴸᴷ¹ Γ + ⦃φ⦄) (dq : ⊢ᴸᴷ¹ Γ + ⦃ψ⦄) :
    (⌜and dp dq⌝ : V) = andRule ⌜Γ⌝ ⌜φ⌝ ⌜ψ⌝ ⌜dp⌝ ⌜dq⌝ := by
  simp [quote_def, typedQuote]

lemma quote_all {φ : Semiproposition L 1} (d : ⊢ᴸᴷ¹ Γ⁺ + ⦃φ.free⦄) :
    (⌜all d⌝ : V) = allRule ⌜Γ⌝ ⌜φ⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_exs {φ : Semiproposition L 1} {t : SyntacticTerm L} (d : ⊢ᴸᴷ¹ Γ + ⦃φ/[t]⦄) :
    (⌜exs (t := t) d⌝ : V) = exsRule ⌜Γ⌝ ⌜φ⌝ ⌜t⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

end quote_simps

omit [L.DecidableEq] in
private lemma coe_semitermVec_quote_eq {k : ℕ} (v : Fin k → SyntacticTerm L) :
    (↑(SemitermVec.val (fun i ↦ (⌜v i⌝ : Bootstrapping.Term ℕ L))) : V) =
      SemitermVec.val (fun i ↦ (⌜v i⌝ : Bootstrapping.Term V L)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [SemitermVec.val_succ, adjoin_def, Nat.cast_add, Nat.cast_one, nat_cast_pair,
      Matrix.vecHead, Matrix.vecTail, Function.comp_def]
    rw [Semiterm.coe_quote_eq_quote', ih (fun i ↦ v i.succ)]

lemma coe_quote_eq {Γ : LK.Sequent L} (d : ⊢ᴸᴷ¹ Γ) : (↑(⌜d⌝ : ℕ) : V) = ⌜d⌝ :=
  match d with
  | identity (k := k) r v => by
      have h := DefinedFunction.sigmaZero_absolute_func V
        (idRule.defined (V := ℕ)) (idRule.defined (V := V))
        ![k, ⌜r⌝, SemitermVec.val (fun i ↦ (⌜v i⌝ : Bootstrapping.Term ℕ L))]
      simpa [quote_identity, Matrix.comp_vecCons', quote_rel_def, coe_semitermVec_quote_eq] using h
  | cut (Γ := Γ) (Δ := Δ) (φ := φ) d₁ d₂ => by
      have h := DefinedFunction.sigmaZero_absolute_func V
        (cutRule.defined (V := ℕ)) (cutRule.defined (V := V)) ![⌜Γ⌝, ⌜Δ⌝, ⌜φ⌝, ⌜d₁⌝, ⌜d₂⌝]
      simpa [quote_cut, Matrix.comp_vecCons', LK.Sequent.coe_quote_eq,
        Semiformula.coe_quote_eq_quote, d₁.coe_quote_eq, d₂.coe_quote_eq] using h
  | contraction (Γ := Γ) (φ := φ) d => by
      have h := DefinedFunction.sigmaZero_absolute_func V
        (contractionRule.defined (V := ℕ)) (contractionRule.defined (V := V)) ![⌜Γ⌝, ⌜φ⌝, ⌜d⌝]
      simpa [quote_contraction, Matrix.comp_vecCons', LK.Sequent.coe_quote_eq,
        Semiformula.coe_quote_eq_quote, d.coe_quote_eq] using h
  | weakening (Γ := Γ) (φ := φ) d => by
      have h := DefinedFunction.sigmaZero_absolute_func V
        (wkRule.defined (V := ℕ)) (wkRule.defined (V := V)) ![⌜Γ⌝, ⌜φ⌝, ⌜d⌝]
      simpa [quote_weakening, Matrix.comp_vecCons', LK.Sequent.coe_quote_eq,
        Semiformula.coe_quote_eq_quote, d.coe_quote_eq] using h
  | verum => by
      have h := DefinedFunction.sigmaZero_absolute_func V
        (verumRule.defined (V := ℕ)) (verumRule.defined (V := V)) ![]
      simpa [quote_verum] using h
  | or (Γ := Γ) (φ := φ) (ψ := ψ) d => by
      have h := DefinedFunction.sigmaZero_absolute_func V
        (orRule.defined (V := ℕ)) (orRule.defined (V := V)) ![⌜Γ⌝, ⌜φ⌝, ⌜ψ⌝, ⌜d⌝]
      simpa [quote_or, Matrix.comp_vecCons', LK.Sequent.coe_quote_eq,
        Semiformula.coe_quote_eq_quote, d.coe_quote_eq] using h
  | and (Γ := Γ) (φ := φ) (ψ := ψ) dp dq => by
      have h := DefinedFunction.sigmaZero_absolute_func V
        (andRule.defined (V := ℕ)) (andRule.defined (V := V)) ![⌜Γ⌝, ⌜φ⌝, ⌜ψ⌝, ⌜dp⌝, ⌜dq⌝]
      simpa [quote_and, Matrix.comp_vecCons', LK.Sequent.coe_quote_eq,
        Semiformula.coe_quote_eq_quote, dp.coe_quote_eq, dq.coe_quote_eq] using h
  | all (Γ := Γ) (φ := φ) d => by
      have h := DefinedFunction.sigmaZero_absolute_func V
        (allRule.defined (V := ℕ)) (allRule.defined (V := V)) ![⌜Γ⌝, ⌜φ⌝, ⌜d⌝]
      simpa [quote_all, Matrix.comp_vecCons', LK.Sequent.coe_quote_eq,
        Semiformula.coe_quote_eq_quote, d.coe_quote_eq] using h
  | exs (Γ := Γ) (φ := φ) (t := t) d => by
      have h := DefinedFunction.sigmaZero_absolute_func V
        (exsRule.defined (V := ℕ)) (exsRule.defined (V := V)) ![⌜Γ⌝, ⌜φ⌝, ⌜t⌝, ⌜d⌝]
      simpa [quote_exs, Matrix.comp_vecCons', LK.Sequent.coe_quote_eq,
        Semiformula.coe_quote_eq_quote, Semiterm.coe_quote_eq_quote, d.coe_quote_eq] using h

end LK.Derivation

@[simp] lemma derivation_of_quote_derivation {Γ : LK.Sequent L} (b : ⊢ᴸᴷ¹ Γ) :
    DerivationOf L (⌜b⌝ : V) ⌜Γ⌝ :=
  (LK.Derivation.typedQuote V b).derivationOf

/-! ### Coding of `Theory.Proof` -/

noncomputable instance (σ : Sentence L) : GödelQuote (T.Proof σ) V :=
  ⟨fun b ↦ ⟪(⌜b.axioms⌝ : V), (⌜(b.derivation : ⊢ᴸᴷ¹ (⦃σ⦄ + ∼b.axioms).map Rewriting.emb)⌝ : V)⟫⟩

omit [T.Δ₁] in
lemma quote_proof_def {σ : Sentence L} (b : T.Proof σ) :
    (⌜b⌝ : V) = ⟪(⌜b.axioms⌝ : V),
      (⌜(b.derivation : ⊢ᴸᴷ¹ (⦃σ⦄ + ∼b.axioms).map Rewriting.emb)⌝ : V)⟫ := rfl

@[simp] lemma proof_of_quote_proof {σ : Sentence L} (b : T.Proof σ) :
    Proof T (⌜b⌝ : V) ⌜σ⌝ := by
  refine ⟨by simpa [quote_proof_def] using quote_sentenceMultiset_isAxiomMultiset b.axioms_mem, ?_⟩
  have hder : DerivationOf L
      (⌜(b.derivation : ⊢ᴸᴷ¹ (⦃σ⦄ + ∼b.axioms).map Rewriting.emb)⌝ : V)
      ⌜((⦃σ⦄ + ∼b.axioms).map Rewriting.emb : LK.Sequent L)⌝ :=
    derivation_of_quote_derivation b.derivation
  have hseq : (⌜((⦃σ⦄ + ∼b.axioms).map Rewriting.emb : LK.Sequent L)⌝ : V) =
      ⦃(⌜σ⌝ : V)⦄ₘ +ₘ multisetNeg L (⌜b.axioms⌝ : V) := by
    have heq : ((⦃σ⦄ + ∼b.axioms).map Rewriting.emb : LK.Sequent L) =
        ⦃(σ : Proposition L)⦄ + ∼LK.Sequent.embed b.axioms := by
      simp [LK.Sequent.embed, Multiset.map_tilde_comm]
    rw [heq, LK.Sequent.quote_add, LK.Sequent.quote_singleton, ← LK.Sequent.multisetNeg_quote]
    rfl
  rw [hseq] at hder
  simpa [quote_proof_def] using hder

omit [T.Δ₁] in
lemma coe_quote_proof_eq {σ : Sentence L} (b : T.Proof σ) : (↑(⌜b⌝ : ℕ) : V) = ⌜b⌝ := by
  simp [quote_proof_def, nat_cast_pair, coe_quote_sentenceMultiset_eq, LK.Derivation.coe_quote_eq]

/-! ### Soundness of coded derivations and proofs in `ℕ` -/

namespace Arithmetic.Bootstrapping

lemma Derivation.sound {d : ℕ} (h : Derivation L d) :
    ∃ Γ : LK.Sequent L, ⌜Γ⌝ = fstIdx d ∧ Nonempty (⊢ᴸᴷ¹ Γ) := by
  induction d using Nat.strongRec
  case ind d ih =>
  rcases h.case with ⟨hs, H⟩
  rcases H with ⟨k, r, v, rfl⟩ |
    ⟨Γ, Δ, p, d₁, d₂, rfl, hΓ, hΔ, ⟨h₁, hd₁⟩, ⟨h₂, hd₂⟩⟩ |
    ⟨Γ, p, d', rfl, hΓ, h', hd'⟩ |
    ⟨Γ, p, d', rfl, hΓ, h', hd'⟩ |
    rfl |
    ⟨Γ, p, q, d', rfl, hΓ, h', hd'⟩ |
    ⟨Γ, p, q, dp, dq, rfl, hΓ, ⟨hp, hdp⟩, ⟨hq, hdq⟩⟩ |
    ⟨Γ, p, d', rfl, hΓ, h', hd'⟩ |
    ⟨Γ, p, t, d', rfl, hΓ, ht, h', hd'⟩
  · have hrel : IsFormula L (^rel k r v) := hs.2 _ (by simp)
    obtain ⟨hr, hv⟩ := IsSemiformula.rel.mp hrel
    have hvdec : ∀ i : Fin k, ∃ t : SyntacticTerm L, ⌜t⌝ = v.[i] :=
      fun i ↦ (hv.nth i.prop).sound
    choose v' hv' using hvdec
    obtain ⟨R, rfl⟩ := (isRel_quote_quote (V := ℕ) (L := L) (x := r) (k := k)).mp (by simp [hr])
    have hv_eq : SemitermVec.val (fun i ↦ (⌜v' i⌝ : Bootstrapping.Term ℕ L)) = v := by
      apply nth_ext' k (by simp) (by simp [hv.lh])
      intro i hik
      let j : Fin k := ⟨i, hik⟩
      calc
        (SemitermVec.val fun i ↦ (⌜v' i⌝ : Bootstrapping.Term ℕ L)).[i]
          = ⌜v' j⌝ := by
            simpa [Semiterm.quote_def] using
              SemitermVec.val_nth_eq (fun i ↦ (⌜v' i⌝ : Bootstrapping.Term ℕ L)) j
        _ = v.[i] := hv' j
    refine ⟨⦃FirstOrder.Semiformula.rel R v', FirstOrder.Semiformula.nrel R v'⦄, ?_,
      ⟨LK.Derivation.identity R v'⟩⟩
    simp [Semiformula.quote_rel, Semiformula.quote_nrel, quote_rel_def, hv_eq]
  · obtain ⟨Γ', hΓ'⟩ :=
      isFormulaMultiset_sound ((DerivationOf.isFormulaMultiset ⟨h₁, hd₁⟩).of_union_left hΓ)
    obtain ⟨Δ', hΔ'⟩ :=
      isFormulaMultiset_sound ((DerivationOf.isFormulaMultiset ⟨h₂, hd₂⟩).of_union_left hΔ)
    have hpf : IsFormula L p :=
      IsFormulaMultiset.singleton_iff.mp
        ((DerivationOf.isFormulaMultiset ⟨h₁, hd₁⟩).of_union_right
          (IsMultiset.singleton_isMultiset p))
    obtain ⟨φ, rfl⟩ := hpf.sound
    obtain ⟨Ξ₁, hΞ₁, ⟨b₁⟩⟩ := ih d₁ (by simp) hd₁
    obtain ⟨Ξ₂, hΞ₂, ⟨b₂⟩⟩ := ih d₂ (by simp) hd₂
    have e₁ : Ξ₁ = Γ' + ⦃φ⦄ := LK.Sequent.quote_inj (V := ℕ) (by simp [hΞ₁, h₁, hΓ'])
    have e₂ : Ξ₂ = Δ' + ⦃∼φ⦄ := LK.Sequent.quote_inj (V := ℕ)
      (by simp [hΞ₂, h₂, hΔ', Semiformula.quote_def])
    exact ⟨Γ' + Δ', by simp [hΓ', hΔ'], ⟨LK.Derivation.cut (b₁.cast e₁) (b₂.cast e₂)⟩⟩
  · rw [fstIdx_contractionRule] at hs
    obtain ⟨Γ', hΓ'⟩ := isFormulaMultiset_sound (hs.of_union_left hΓ)
    have hpf : IsFormula L p :=
      IsFormulaMultiset.singleton_iff.mp (hs.of_union_right (IsMultiset.singleton_isMultiset p))
    obtain ⟨φ, rfl⟩ := hpf.sound
    obtain ⟨Ξ, hΞ, ⟨b⟩⟩ := ih d' (by simp) hd'
    have e : Ξ = Γ' + ⦃φ, φ⦄ := LK.Sequent.quote_inj (V := ℕ)
      (by simp [hΞ, h', hΓ', IsMultiset.union_assoc hΓ
        (IsMultiset.singleton_isMultiset _) (IsMultiset.singleton_isMultiset _)])
    exact ⟨Γ' + ⦃φ⦄, by simp [hΓ'], ⟨LK.Derivation.contraction (b.cast e)⟩⟩
  · rw [fstIdx_wkRule] at hs
    obtain ⟨Γ', hΓ'⟩ := isFormulaMultiset_sound (hs.of_union_left hΓ)
    have hpf : IsFormula L p :=
      IsFormulaMultiset.singleton_iff.mp (hs.of_union_right (IsMultiset.singleton_isMultiset p))
    obtain ⟨φ, rfl⟩ := hpf.sound
    obtain ⟨Ξ, hΞ, ⟨b⟩⟩ := ih d' (by simp) hd'
    have e : Ξ = Γ' := LK.Sequent.quote_inj (V := ℕ) (by simp [hΞ, h', hΓ'])
    exact ⟨Γ' + ⦃φ⦄, by simp [hΓ'], ⟨LK.Derivation.weakening (φ := φ) (b.cast e)⟩⟩
  · exact ⟨⦃⊤⦄, by simp, ⟨LK.Derivation.verum⟩⟩
  · rw [fstIdx_orRule] at hs
    obtain ⟨Γ', hΓ'⟩ := isFormulaMultiset_sound (hs.of_union_left hΓ)
    have hpq : IsFormula L (p ^⋎ q) :=
      IsFormulaMultiset.singleton_iff.mp (hs.of_union_right (IsMultiset.singleton_isMultiset _))
    obtain ⟨hpf, hqf⟩ := IsSemiformula.or.mp hpq
    obtain ⟨φ, rfl⟩ := hpf.sound
    obtain ⟨ψ, rfl⟩ := hqf.sound
    obtain ⟨Ξ, hΞ, ⟨b⟩⟩ := ih d' (by simp) hd'
    have e : Ξ = Γ' + ⦃φ, ψ⦄ := LK.Sequent.quote_inj (V := ℕ)
      (by simp [hΞ, h', hΓ', IsMultiset.union_assoc hΓ
        (IsMultiset.singleton_isMultiset _) (IsMultiset.singleton_isMultiset _)])
    exact ⟨Γ' + ⦃φ ⋎ ψ⦄, by simp [hΓ'], ⟨LK.Derivation.or (b.cast e)⟩⟩
  · rw [fstIdx_andRule] at hs
    obtain ⟨Γ', hΓ'⟩ := isFormulaMultiset_sound (hs.of_union_left hΓ)
    have hpq : IsFormula L (p ^⋏ q) :=
      IsFormulaMultiset.singleton_iff.mp (hs.of_union_right (IsMultiset.singleton_isMultiset _))
    obtain ⟨hpf, hqf⟩ := IsSemiformula.and.mp hpq
    obtain ⟨φ, rfl⟩ := hpf.sound
    obtain ⟨ψ, rfl⟩ := hqf.sound
    obtain ⟨Ξp, hΞp, ⟨bp⟩⟩ := ih dp (by simp) hdp
    obtain ⟨Ξq, hΞq, ⟨bq⟩⟩ := ih dq (by simp) hdq
    have ep : Ξp = Γ' + ⦃φ⦄ := LK.Sequent.quote_inj (V := ℕ) (by simp [hΞp, hp, hΓ'])
    have eq : Ξq = Γ' + ⦃ψ⦄ := LK.Sequent.quote_inj (V := ℕ) (by simp [hΞq, hq, hΓ'])
    exact ⟨Γ' + ⦃φ ⋏ ψ⦄, by simp [hΓ'], ⟨LK.Derivation.and (bp.cast ep) (bq.cast eq)⟩⟩
  · rw [fstIdx_allRule] at hs
    obtain ⟨Γ', hΓ'⟩ := isFormulaMultiset_sound (hs.of_union_left hΓ)
    have hap : IsFormula L (^∀ p) :=
      IsFormulaMultiset.singleton_iff.mp (hs.of_union_right (IsMultiset.singleton_isMultiset _))
    have hp1 : IsSemiformula L 1 p := by simpa using IsSemiformula.all.mp hap
    obtain ⟨φ, rfl⟩ := hp1.sound
    obtain ⟨Ξ, hΞ, ⟨b⟩⟩ := ih d' (by simp) hd'
    have e : Ξ = Γ'⁺ + ⦃φ.free⦄ := LK.Sequent.quote_inj (V := ℕ) (by
      rw [hΞ, h', ← hΓ', LK.Sequent.multisetShift_quote]
      simp [Semiformula.quote_def])
    exact ⟨Γ' + ⦃∀¹ φ⦄, by simp [hΓ'], ⟨LK.Derivation.all (b.cast e)⟩⟩
  · rw [fstIdx_exsRule] at hs
    obtain ⟨Γ', hΓ'⟩ := isFormulaMultiset_sound (hs.of_union_left hΓ)
    have hep : IsFormula L (^∃ p) :=
      IsFormulaMultiset.singleton_iff.mp (hs.of_union_right (IsMultiset.singleton_isMultiset _))
    have hp1 : IsSemiformula L 1 p := by simpa using IsSemiformula.exs.mp hep
    obtain ⟨φ, rfl⟩ := hp1.sound
    obtain ⟨t', rfl⟩ := ht.sound
    obtain ⟨Ξ, hΞ, ⟨b⟩⟩ := ih d' (by simp) hd'
    have e : Ξ = Γ' + ⦃φ/[t']⦄ := LK.Sequent.quote_inj (V := ℕ)
      (by simp [hΞ, h', hΓ', substs1, Matrix.constant_eq_singleton,
        Semiformula.quote_def, Semiterm.quote_def])
    exact ⟨Γ' + ⦃∃¹ φ⦄, by simp [hΓ'], ⟨LK.Derivation.exs (t := t') (b.cast e)⟩⟩

lemma Proof.sound {p : ℕ} {σ : Sentence L} (h : Proof T p (⌜σ⌝ : ℕ)) : T ⊢ σ := by
  obtain ⟨A, hA, hAq⟩ := isAxiomMultiset_sound h.1
  obtain ⟨Γ, hΓq, ⟨d⟩⟩ := h.2.2.sound
  have hΓ : Γ = (⦃σ⦄ + ∼A).map Rewriting.emb := by
    apply LK.Sequent.quote_inj (V := ℕ)
    have hseq : (⦃σ⦄ + ∼A).map Rewriting.emb = ⦃(σ : Proposition L)⦄ + ∼LK.Sequent.embed A := by
      simp [LK.Sequent.embed, Multiset.map_tilde_comm]
    rw [hΓq, h.2.1, hseq, LK.Sequent.quote_add, LK.Sequent.quote_singleton,
      ← LK.Sequent.multisetNeg_quote, ← quote_sentenceMultiset_def, hAq]
    rfl
  exact ⟨⟨A, hA, d.cast hΓ⟩⟩

lemma Provable.sound {σ : Sentence L} (h : Provable T (⌜σ⌝ : ℕ)) : T ⊢ σ := by
  obtain ⟨_, hp⟩ := h
  exact hp.sound

end Arithmetic.Bootstrapping

end FFL.FirstOrder
