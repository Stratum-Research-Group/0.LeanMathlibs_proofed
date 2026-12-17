import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.HomogeneousParameters
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.LaurentDescent.NormalizedBlowups
import Desingularization.FunctorialResolution.SncCharts.RingEquivInvariance
namespace Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.RadicalsAndLocalizations
universe u

section

open IsLocalRing

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.isLocalization_powers_of {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S) (hψ : Function.Injective ψ) (h : R)
    (hu : IsUnit (ψ h)) (hs : ∀ s : S, ∃ (n : ℕ) (b : R), s * ψ h ^ n = ψ b) :
    @IsLocalization R _ (Submonoid.powers h) S _ ψ.toAlgebra := by
  let _ := ψ.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    show IsUnit (ψ (h ^ n))
    rw [map_pow]
    exact hu.pow n
  · intro s
    obtain ⟨n, b, hb⟩ := hs s
    refine ⟨⟨b, ⟨h ^ n, n, rfl⟩⟩, ?_⟩
    show s * ψ (h ^ n) = ψ b
    rw [map_pow]
    exact hb
  · intro x y hxy
    exact ⟨1, by rw [hψ hxy]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.integralClosure_integralClosure_restrictScalars {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (B0 : Subalgebra A K) :
    (integralClosure ((integralClosure B0 K).restrictScalars A) K).restrictScalars A =
      (integralClosure B0 K).restrictScalars A := by
  apply le_antisymm
  · intro y hy
    have hy' : IsIntegral (integralClosure B0 K) y := hy
    let C := integralClosure B0 K
    letI aBC : Algebra B0 C := C.algebra
    letI aCK : Algebra C K := C.toAlgebra
    letI aBK : Algebra B0 K := B0.toAlgebra
    letI : @IsScalarTower B0 C K aBC.toSMul aCK.toSMul aBK.toSMul :=
      @IsScalarTower.of_algebraMap_eq B0 C K B0.toCommSemiring C.toCommSemiring inferInstance
        aBC aCK aBK (fun _ => rfl)
    letI : Algebra.IsIntegral B0 C := integralClosure.algebraIsIntegral
    exact isIntegral_trans (R := B0) (A := C) y hy'
  · intro y hy
    exact (isIntegral_algebraMap : IsIntegral ((integralClosure B0 K).restrictScalars A)
      (algebraMap ((integralClosure B0 K).restrictScalars A) K ⟨y, hy⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.snc_of_radical_eq {R : Type u} [CommRing R] [IsLocalRing R] {I J : Ideal R} (h : I.radical = J.radical)
    (hs : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R I Fin.elim0) : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R J Fin.elim0 := by
  obtain ⟨hN, m, z, hz, hd, S, σ, hI, hC, hinj⟩ := hs
  exact ⟨hN, m, z, hz, hd, S, σ, h ▸ hI, hC, hinj⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.snc_map_ringEquiv {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
    (e : R ≃+* R') (I : Ideal R) (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R I Fin.elim0) : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R' (I.map (e : R →+* R')) Fin.elim0 := by
  have h' := _root_.Desingularization.FunctorialResolution.SncCharts.isSimpleNormalCrossing_of_ringEquiv e _ _ h
  have hcol : (fun l : Fin 0 => ((Fin.elim0 l : Ideal R)).map (e : R →+* R')) = Fin.elim0 :=
    funext fun l => l.elim0
  rw [hcol] at h'
  exact h'

end

end

end Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.RadicalsAndLocalizations
