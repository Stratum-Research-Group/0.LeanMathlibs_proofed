import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LevelFiltration
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.UpperTriangularCanonicalForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ResidueReduction

variable {m : ℕ}

def relativeLevel {R : Type u} [CommRing R] (r d : ℕ) (c : Matrix (Fin m) (Fin m) (Polynomial R)) : Prop :=
  ∀ a l : Fin m, (a : ℕ) = l + r → (c a l).natDegree ≤ d

theorem spec_normalForm {p : ℕ} [Fact p.Prime] (hS : Spectrum.{u} p) {κ : Type u} [Field κ] [CharP κ p]
    [IsSepClosed κ] {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedDegree J) {E : Type u} [Field E]
    (T : κ →+* E) (hT : SeparableHom p T) (c : Matrix (Fin m) (Fin m) (Polynomial E))
    (hc : Stabilizer (Polynomial.C.comp T) J c) (h0 : c.map (fun f => f.coeff 0) = 1)
    (a l : Fin m) (k : ℕ) (hk : (c a l).coeff k ≠ 0) :
    ∃ c₀ : Matrix (Fin m) (Fin m) (Polynomial κ), Stabilizer Polynomial.C J c₀ ∧
      c₀.map (fun f => f.coeff 0) = 1 ∧ (c₀ a l).coeff k ≠ 0 ∧
      (∀ a' l' k', (c a' l').coeff k' = 0 → (c₀ a' l').coeff k' = 0) ∧
      (∀ r, level r c → level r c₀) ∧ (∀ r d, relativeLevel r d c → relativeLevel r d c₀) := by
  obtain ⟨c₀, hst, hnz, hz⟩ := isCurve_spec hS hJ T hT c hc a l k hk
  have hz' : ∀ a' l', c a' l' = 0 → c₀ a' l' = 0 := by
    intro a' l' h
    ext k'
    rw [Polynomial.coeff_zero]
    apply hz
    rw [h, Polynomial.coeff_zero]
  refine ⟨c₀, hst, ?_, hnz, hz, fun r hr a' l' h1 h2 => hz' a' l' (hr a' l' h1 h2), ?_⟩
  · ext a' l'
    by_cases h : a' = l'
    · subst h
      simp [hst.1.1 a']
    · have := congrFun (congrFun h0 a') l'
      simp only [Matrix.map_apply, Matrix.one_apply_ne h] at this ⊢
      exact hz a' l' 0 this
  · intro r d hr a' l' h
    have h1 := hr a' l' h
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at h1 ⊢
    intro N hN
    exact hz a' l' N (h1 N hN)

theorem coeff_ne_zero_of_ne_one {R : Type u} [CommRing R] {c : Matrix (Fin m) (Fin m) (Polynomial R)}
    (hc : IsUpperTriangular c) (h1 : c ≠ 1) : ∃ a l k, a ≠ l ∧ (c a l).coeff k ≠ 0 := by
  by_contra hne
  push Not at hne
  apply h1
  ext a l k
  by_cases h : a = l
  · subst h
    rw [hc.1, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne h, hne a l k h, Polynomial.coeff_zero]

structure ReductionData (p : ℕ) {κ : Type u} [Field κ] (J : Set (MvPolynomial (Fin m) κ)) where
  r : ℕ
  d : ℕ
  hr : 1 ≤ r
  hd : 1 ≤ d
  G1 : ∀ (F : Type u) [Field F] (T : κ →+* F), SeparableHom p T → ∀ c : Matrix (Fin m) (Fin m) (Polynomial F),
    Stabilizer (Polynomial.C.comp T) J c → c.map (fun f => f.coeff 0) = 1 → level (r + 1) c → c = 1
  G2 : ∀ (F : Type u) [Field F] (T : κ →+* F), SeparableHom p T → ∀ c : Matrix (Fin m) (Fin m) (Polynomial F),
    Stabilizer (Polynomial.C.comp T) J c → c.map (fun f => f.coeff 0) = 1 → level r c → relativeLevel r (d - 1) c → c = 1
  ex : ∃ c : Matrix (Fin m) (Fin m) (Polynomial κ), Stabilizer Polynomial.C J c ∧
    c.map (fun f => f.coeff 0) = 1 ∧ level r c ∧ relativeLevel r d c ∧ c ≠ 1

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.UpperTriangularCanonicalForm
