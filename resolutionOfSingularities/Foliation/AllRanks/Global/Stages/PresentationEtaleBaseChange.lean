import Foliation.AllRanks.Global.Stages.PresentationsPermuted

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

set_option backward.isDefEq.respectTransparency false

section et

variable {A B A₂ : Type v} [CommRing A] [CommRing B] [Algebra A B] [CommRing A₂] [Algebra A A₂]
  {ρ n : ℕ} {T : Type u} [CommRing T]

def presentationBaseChange (cT : Fin ρ → Fin ρ → Fin ρ → A) (D2 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A₂))
    (b : Fin n → B) (π2 : MvPolynomial (Fin n) A₂ →+* T) : PointedDatum.{u, v} T :=
  ⟨MvPolynomial (Fin n) A₂,
    ⟨ρ + n, D2, presentationStructureConst (fun a a' c => algebraMap A A₂ (cT a a' c)),
      (presentationKer (A := A) b).map (MvPolynomial.map (algebraMap A A₂))⟩, n, π2⟩

theorem isBaseChangeMove_presentationBaseChange {δ : Fin ρ → IntDerivation A} {δ₂ : Fin ρ → IntDerivation A₂} {cT : Fin ρ → Fin ρ → Fin ρ → A}
    {D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)} {D2 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A₂)}
    (hD : IsPresentationAction δ D0) (hD2 : IsPresentationAction δ₂ D2)
    (hδ : ∀ a x, δ₂ a (algebraMap A A₂ x) = algebraMap A A₂ (δ a x))
    (b : Fin n → B) (τ : B →+* T) (π2 : MvPolynomial (Fin n) A₂ →+* T)
    (hπ : π2.comp (MvPolynomial.map (algebraMap A A₂)) = τ.comp (MvPolynomial.aeval (R := A) b).toRingHom) :
    IsBaseChangeMove (presentationPointedDatum cT D0 b τ) (presentationBaseChange cT D2 b π2) := by
  refine ⟨MvPolynomial.map (algebraMap A A₂), rfl, 1, by simp, ?_, rfl, hπ, rfl⟩
  intro i f
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Fin.cast_eq_self]
  show D2 i (MvPolynomial.map (algebraMap A A₂) f) = MvPolynomial.map (algebraMap A A₂) (D0 i f)
  refine derivation_mvPolynomial_ext_along (MvPolynomial.map (algebraMap A A₂)) (D2 i) (D0 i) ?_ ?_ f
  · intro x
    induction i using Fin.addCases with
    | left a => rw [map_C, hD2.1, hD.1, map_C, hδ]
    | right j => rw [map_C, hD2.2.2.1, hD.2.2.1, map_zero]
  · intro k
    induction i using Fin.addCases with
    | left a => rw [map_X, hD2.2.1, hD.2.1, map_zero]
    | right j =>
      rw [map_X, hD2.2.2.2, hD.2.2.2]
      split_ifs <;> simp

theorem presentationBaseChange_ok {B₂ : Type v} [CommRing B₂] [Algebra A₂ B₂] {δ₂ : Fin ρ → IntDerivation A₂}
    {cT : Fin ρ → Fin ρ → Fin ρ → A} {pi₂ : Ideal A₂} {n₂ : ℕ} {b₂ : Fin n₂ → B₂}
    (hP2 : IsLogDerivationPair δ₂ (fun a a' c => algebraMap A A₂ (cT a a' c)) pi₂ b₂)
    {D2 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A₂)} (hD2 : IsPresentationAction δ₂ D2)
    (b : Fin n → B) (π2 : MvPolynomial (Fin n) A₂ →+* T)
    (hR : (presentationKer (A := A) b).map (MvPolynomial.map (algebraMap A A₂)) ≤ RingHom.ker π2) :
    (presentationBaseChange cT D2 b π2).IsDatumWithIdealInKer := by
  have hnoeth := hP2.isNoetherianRing_source
  refine ⟨⟨(inferInstance : IsNoetherianRing (MvPolynomial (Fin n) A₂)), ?_, Presentation.anchor_of_commutator _ (Presentation.presentationAction_commutator hP2.lie_eq_sum hD2)⟩, hR⟩
  intro k hk
  have := (hP2.natCast_isUnit k hk).map (C : A₂ →+* MvPolynomial (Fin n) A₂)
  simpa using this

end et

end Foliation.AllRanks.Global.Stages

end
