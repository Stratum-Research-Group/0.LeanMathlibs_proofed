import Desingularization.FunctorialResolution.GroupoidSmoothness.EtaleChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.GroupoidPoints
import Desingularization.FunctorialResolution.GroupoidSmoothness.SeparabilityOfProducts
import Desingularization.FunctorialResolution.GroupoidSmoothness.AdicEtaleLifting
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

theorem isSeparableHom_minimalPrimes_of_etale {R TY : Type u} [CommRing R] [IsDomain R] [CommRing TY] [Nontrivial TY]
    [IsNoetherianRing TY] {l : ℕ} (φ : R →+* TY) (β : Fin l → TY) (h : (MvPolynomial.eval₂Hom φ β).Etale) :
    IsReduced TY ∧ ∀ Q ∈ minimalPrimes TY, IsSeparableHom ((Ideal.Quotient.mk Q).comp φ) := by
  letI : Algebra R TY := φ.toAlgebra
  letI : Algebra (MvPolynomial (Fin l) R) TY := (MvPolynomial.eval₂Hom φ β).toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin l) R) TY := h
  haveI : IsScalarTower R (MvPolynomial (Fin l) R) TY := IsScalarTower.of_algebraMap_eq fun a => by
    change φ a = MvPolynomial.eval₂Hom φ β (MvPolynomial.C a)
    rw [MvPolynomial.eval₂Hom_C]
  haveI hred : IsReduced TY := isReduced_of_etale_of_isDomain (A := MvPolynomial (Fin l) R)
  have hsep : IsSeparableOver R TY := (isSeparableOver_of_etale_mvPolynomial R (l := l) (T := TY)).1
  haveI : Module.Flat R TY := Module.Flat.trans R (MvPolynomial (Fin l) R) TY
  have hnzd : ∀ a : R, a ≠ 0 → algebraMap R TY a ∈ nonZeroDivisors TY := by
    intro a ha
    have hreg : IsSMulRegular TY a :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    apply hreg
    show a • x = a • (0 : TY)
    rw [Algebra.smul_def, hx, smul_zero]
  refine ⟨hred, fun Q hQ => ?_⟩
  exact isSeparableHom_algebraMap (isSeparableOver_quotient_minimalPrimes R hnzd hsep Q hQ)

theorem adic_lift_of_points : AdicLiftOfPoints.{u} := by
  intro k R _ _ _ _ r I TY _ _ l aT bT βT haT hbT xT hxT hsrc htgt Λ _ can O _ _ T hT m hm ρm σP βO hσ hβ
  haveI := hT
  letI : Algebra (MvPolynomial (Fin l) R) TY := (MvPolynomial.eval₂Hom aT βT).toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin l) R) TY := haT
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, -⟩ := formallyEtale_lift_adic (A := MvPolynomial (Fin l) R) (B := TY) T m hm
    (MvPolynomial.eval₂Hom σP βO) (ρm.comp can) (by
      apply MvPolynomial.ringHom_ext
      · intro a
        have := RingHom.congr_fun hσ a
        simp only [RingHom.comp_apply] at this
        simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, MvPolynomial.eval₂Hom_C]
        exact this.symm
      · intro i
        simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, MvPolynomial.eval₂Hom_X']
        exact (hβ i).symm)
  have hψa : ψ.comp aT = σP := by
    ext a
    have := RingHom.congr_fun hψ1 (MvPolynomial.C a)
    simpa [RingHom.algebraMap_toAlgebra] using this
  have hxker : separablePart k R r I ≤ RingHom.ker xT := by
    intro a ha
    rw [RingHom.mem_ker]
    rcases subsingleton_or_nontrivial TY with hs | hs
    · exact Subsingleton.elim _ _
    · obtain ⟨hred, hA⟩ := isSeparableHom_minimalPrimes_of_etale aT βT haT
      obtain ⟨-, hB⟩ := isSeparableHom_minimalPrimes_of_etale bT βT hbT
      have hn := isNilpotent_of_mem_closureIdeal I TY xT hxT (fun Q hQ => by
        rw [hsrc, htgt]; exact ⟨hA Q hQ, hB Q hQ⟩) a ha
      exact hn.eq_zero
  refine ⟨ψ.comp xT, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [RingHom.mem_ker, RingHom.comp_apply, (RingHom.mem_ker).mp (hxker ha), map_zero]
  · unfold pointSource at hsrc ⊢
    rw [RingHom.comp_assoc, hsrc, hψa]
  · unfold pointTarget at htgt ⊢
    rw [RingHom.comp_assoc, htgt, ← RingHom.comp_assoc, hψ2]
  · unfold pointMatrix
    ext i j
    simp only [Matrix.map_apply, RingHom.comp_apply]
    exact RingHom.congr_fun hψ2 (xT (genericMatrix k R r i j))

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
