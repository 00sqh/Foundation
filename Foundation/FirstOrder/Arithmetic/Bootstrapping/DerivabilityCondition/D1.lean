module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax

@[expose] public section
/-!
# Hilbert-Bernays-Löb derivability condition $\mathbf{D1}$ and soundness of internal
provability.
-/

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open FirstOrder

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {T : Theory L} [T.Δ₁]

open Classical in
lemma derivable_quote {Γ : LK.Sequent L} (d : ⊢ᴸᴷ¹ Γ) : Derivable L (⌜Γ⌝ : V) :=
  ⟨⌜d⌝, derivation_of_quote_derivation d⟩

open Classical in
/-- Hilbert–Bernays provability condition D1 -/
theorem internalize_provability {φ : Sentence L} : T ⊢ φ → Provable T (⌜φ⌝ : V) := fun ⟨b⟩ ↦
  ⟨⌜b⌝, proof_of_quote_proof b⟩

open Classical in
theorem internal_provable_of_outer_provable {φ : Sentence L} : T ⊢ φ → T.internalize V ⊢ ⌜φ⌝ :=
  fun h ↦ by simpa [TProvable.iff_provable] using! internalize_provability (V := V) h

open Classical in
@[simp] lemma Provable.complete {φ : Sentence L} :
    T.internalize ℕ ⊢ ⌜φ⌝ ↔ T ⊢ φ :=
  ⟨by simpa [TProvable.iff_provable] using! Provable.sound, internal_provable_of_outer_provable⟩

open Classical in
@[simp] lemma provable_iff_provable {T : Theory L} [T.Δ₁] {φ : Sentence L} :
    Provable T (⌜φ⌝ : ℕ) ↔ T ⊢ φ := by simpa [TProvable.iff_provable] using! Provable.complete

end FFL.FirstOrder.Arithmetic.Bootstrapping
