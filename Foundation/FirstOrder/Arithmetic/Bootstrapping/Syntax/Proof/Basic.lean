module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Derivation
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped FFL.FirstOrder.Arithmetic.IsMultiset

namespace FFL

open FirstOrder Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable {T U : Theory L} [T.Δ₁] [U.Δ₁]

namespace FirstOrder.Arithmetic.Bootstrapping

/-! ### Axiom multisets -/

variable (T)

def IsAxiomMultiset (a : V) : Prop :=
  IsSentenceMultiset L a ∧ ∀ p ∈ domain a, p ∈ T.Δ₁Class

noncomputable def isAxiomMultiset : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “a. !(isSentenceMultiset L).sigma a ∧ ∃ d <⁺ 2 * a, !domainDef d a ∧
    ∀ p ∈' d, !T.Δ₁ch.sigma p”)
  (.mkPi “a. !(isSentenceMultiset L).pi a ∧ ∀ d <⁺ 2 * a, !domainDef d a →
    ∀ p ∈' d, !T.Δ₁ch.pi p”)

variable {T}

private lemma forall_le_domain_iff {s : V} {P : V → Prop} :
    (∀ d ≤ 2 * s, d = domain s → P d) ↔ P (domain s) :=
  ⟨fun H ↦ H (domain s) (by simp) rfl, fun h _ _ hd ↦ hd ▸ h⟩

namespace IsAxiomMultiset

instance defined : 𝚫ᴬ₁-Predicate[V] IsAxiomMultiset T via isAxiomMultiset T := .mk
  ⟨fun v ↦ by simp [isAxiomMultiset, forall_le_domain_iff],
   fun v ↦ by simp [isAxiomMultiset, IsAxiomMultiset]⟩

instance definable : 𝚫ᴬ₁-Predicate[V] IsAxiomMultiset T := defined.to_definable

instance definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Predicate[V] IsAxiomMultiset T :=
  .of_deltaOne definable

lemma isSentenceMultiset {a : V} (h : IsAxiomMultiset T a) : IsSentenceMultiset L a := h.1

lemma isFormulaMultiset {a : V} (h : IsAxiomMultiset T a) : IsFormulaMultiset L a :=
  h.1.isFormulaMultiset

lemma isMultiset {a : V} (h : IsAxiomMultiset T a) : IsMultiset a := h.1.1

lemma mem {a p : V} (h : IsAxiomMultiset T a) (hp : p ∈ domain a) : p ∈ T.Δ₁Class := h.2 p hp

@[simp] lemma empty : IsAxiomMultiset T (∅ : V) :=
  ⟨IsSentenceMultiset.empty, fun _ hp ↦ by simp at hp⟩

lemma singleton {p : V} (hs : IsSentence L p) (hT : p ∈ T.Δ₁Class) :
    IsAxiomMultiset T (⦃p⦄ₘ : V) :=
  ⟨IsSentenceMultiset.singleton_iff.mpr hs, fun q hq ↦ by
    simpa [show q = p by simpa using hq] using hT⟩

lemma union {a b : V} (ha : IsAxiomMultiset T a) (hb : IsAxiomMultiset T b) :
    IsAxiomMultiset T (a +ₘ b) :=
  ⟨ha.1.union hb.1, fun p hp ↦ by
    rcases (by simpa using hp : p ∈ domain a ∨ p ∈ domain b) with h | h
    · exact ha.2 p h
    · exact hb.2 p h⟩

lemma of_ss (h : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) {a : V} (ha : IsAxiomMultiset T a) :
    IsAxiomMultiset U a :=
  ⟨ha.1, fun p hp ↦ h (ha.2 p hp)⟩

end IsAxiomMultiset

/-! ### Theory proofs and provability predicate -/

variable (T)

def Proof (p φ : V) : Prop :=
  IsAxiomMultiset T (π₁ p) ∧ DerivationOf L (π₂ p) (⦃φ⦄ₘ +ₘ multisetNeg L (π₁ p))

def Provable (φ : V) : Prop := ∃ p, Proof T p φ

noncomputable def proof : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma “p φ. ∃ a <⁺ p, !pi₁Def a p ∧ ∃ d <⁺ p, !pi₂Def d p ∧
    !(isAxiomMultiset T).sigma a ∧ ∃ na, !(multisetNegGraph L) na a ∧
    ∃ s, !multisetAddSingletonDef s na φ ∧ !(derivationOf L).sigma d s”)
  (.mkPi “p φ. ∀ a <⁺ p, !pi₁Def a p → ∀ d <⁺ p, !pi₂Def d p →
    !(isAxiomMultiset T).pi a ∧ ∀ na, !(multisetNegGraph L) na a →
    ∀ s, !multisetAddSingletonDef s na φ → !(derivationOf L).pi d s”)

noncomputable def provable : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “φ. ∃ p, !(proof T).sigma p φ”

noncomputable abbrev provabilityPred (σ : Sentence L) : ArithmeticSentence :=
  (provable T).val/[⌜σ⌝]

noncomputable def provabilityPred' (σ : Sentence L) : 𝚺ᴬ₁.Sentence := .mkSigma
  “!(provable T) !!(⌜σ⌝)”

-- Proving this by `rfl` overflows memory on Lean v4.33.1.
@[simp] lemma provabilityPred'_val (σ : Sentence L) :
    (provabilityPred' T σ).val = provabilityPred T σ := by
  unfold provabilityPred' provabilityPred
  simp only [Bounding.HierarchySymbol.Semiformula.val_mkSigma]

variable {T}

section definability

private lemma multisetNeg_union_comm {a φ : V} (ha : IsAxiomMultiset T a) :
    multisetNeg L a +ₘ ⦃φ⦄ₘ = ⦃φ⦄ₘ +ₘ multisetNeg L a :=
  IsMultiset.union_comm ha.isFormulaMultiset.multisetNeg.1 (IsMultiset.singleton_isMultiset φ)

private lemma forall_le_pi₁_iff {p : V} {P : V → Prop} :
    (∀ a ≤ p, a = π₁ p → P a) ↔ P (π₁ p) :=
  ⟨fun H ↦ H (π₁ p) (by simp) rfl, fun h _ _ ha ↦ ha ▸ h⟩

private lemma forall_le_pi₂_iff {p : V} {P : V → Prop} :
    (∀ d ≤ p, d = π₂ p → P d) ↔ P (π₂ p) :=
  ⟨fun H ↦ H (π₂ p) (by simp) rfl, fun h _ _ hd ↦ hd ▸ h⟩

instance Proof.defined : 𝚫ᴬ₁-Relation[V] Proof T via proof T := .mk
  ⟨fun v ↦ by simp [proof, forall_le_pi₁_iff, forall_le_pi₂_iff],
   fun v ↦ by
    suffices (IsAxiomMultiset T (π₁ (v 0)) ∧
        DerivationOf L (π₂ (v 0)) (multisetNeg L (π₁ (v 0)) +ₘ ⦃v 1⦄ₘ)) ↔
        Proof T (v 0) (v 1) by
      simpa [proof] using this
    exact and_congr_right fun hax ↦ by rw [multisetNeg_union_comm hax]⟩

instance Proof.definable : 𝚫ᴬ₁-Relation[V] Proof T := Proof.defined.to_definable

instance Proof.definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Relation[V] Proof T :=
  Proof.definable.of_deltaOne

instance Provable.defined : 𝚺ᴬ₁-Predicate[V] Provable T via provable T :=
  .mk fun v ↦ by simp [provable, Provable]

instance Provable.definable : 𝚺ᴬ₁-Predicate[V] Provable T := Provable.defined.to_definable

/-- instance for definability tactic -/
instance Provable.definable' : 𝚺ᴬ_[0 + 1]-Predicate[V] Provable T := Provable.definable

end definability

namespace Proof

lemma isAxiomMultiset {p φ : V} (h : Proof T p φ) : IsAxiomMultiset T (π₁ p) := h.1

lemma derivationOf {p φ : V} (h : Proof T p φ) :
    DerivationOf L (π₂ p) (⦃φ⦄ₘ +ₘ multisetNeg L (π₁ p)) := h.2

lemma isFormula {p φ : V} (h : Proof T p φ) : IsFormula L φ :=
  IsFormulaMultiset.singleton_iff.mp
    (h.2.isFormulaMultiset.of_union_left (IsMultiset.singleton_isMultiset φ))

lemma of_ss (h : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) {p φ : V} (hp : Proof T p φ) :
    Proof U p φ :=
  ⟨hp.1.of_ss h, hp.2⟩

lemma ofDerivation {d φ : V} (hd : DerivationOf L d ⦃φ⦄ₘ) : Proof T ⟪∅, d⟫ φ :=
  ⟨by simp, by simpa [IsMultiset.union_empty (IsMultiset.singleton_isMultiset φ)] using hd⟩

lemma unique {p φ ψ : V} (hφ : Proof T p φ) (hψ : Proof T p ψ) : φ = ψ := by
  have heq : ⦃φ⦄ₘ +ₘ multisetNeg L (π₁ p) = ⦃ψ⦄ₘ +ₘ multisetNeg L (π₁ p) :=
    hφ.2.1.symm.trans hψ.2.1
  have hcount : IsMultiset.count (⦃φ⦄ₘ : V) φ + IsMultiset.count (multisetNeg L (π₁ p)) φ =
      IsMultiset.count (⦃ψ⦄ₘ : V) φ + IsMultiset.count (multisetNeg L (π₁ p)) φ := by
    simpa only [IsMultiset.count_union] using congrArg (IsMultiset.count · φ) heq
  have h1 : (if φ = ψ then (1 : V) else 0) = 1 := by
    simpa [IsMultiset.count_singleton] using (add_right_cancel hcount).symm
  by_contra hne
  simp [hne] at h1

end Proof

namespace Provable

lemma isFormula {φ : V} (h : Provable T φ) : IsFormula L φ := by
  obtain ⟨_, hp⟩ := h; exact hp.isFormula

lemma of_ss (h : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) {φ : V} : Provable T φ → Provable U φ := by
  rintro ⟨p, hp⟩; exact ⟨p, hp.of_ss h⟩

lemma ofDerivable {φ : V} (h : Derivable L ⦃φ⦄ₘ) : Provable T φ := by
  obtain ⟨d, hd⟩ := h; exact ⟨⟪∅, d⟫, Proof.ofDerivation hd⟩

lemma byAxm {φ : V} (hs : IsSentence L φ) (hT : φ ∈ T.Δ₁Class) : Provable T φ := by
  obtain ⟨d, hd⟩ := Derivable.eta hs.isFormula
  exact ⟨⟪⦃φ⦄ₘ, d⟫, by simpa using IsAxiomMultiset.singleton hs hT, by simpa using hd⟩

end Provable

end FirstOrder.Arithmetic.Bootstrapping

end FFL
