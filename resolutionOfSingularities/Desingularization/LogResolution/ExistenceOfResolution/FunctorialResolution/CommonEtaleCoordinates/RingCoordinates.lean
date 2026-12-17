import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.EtaleFromResidueBasis
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.LinearAlgebra
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.ResidueCotangentMaps
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.RingCoordinates
open TensorProduct

universe u

section

variable {A B : Type u} [CommRing A] [CommRing B]

section

variable [Algebra A B] (q : Ideal B) [q.IsPrime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.isEtaleAt_of_ker_sup_eq_top [Algebra.Smooth A B] {c : ℕ} (β : Fin c → B)
    [FiniteDimensional (IsLocalRing.ResidueField (Localization.AtPrime q))
      (IsLocalRing.ResidueField (Localization.AtPrime q) ⊗[Localization.AtPrime q]
        Ω[Localization.AtPrime q⁄ℤ])]
    (h : LinearMap.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q) ⊔ Submodule.span (IsLocalRing.ResidueField (Localization.AtPrime q))
      (Set.range fun i => (1 : IsLocalRing.ResidueField (Localization.AtPrime q)) ⊗ₜ[Localization.AtPrime q]
        KaehlerDifferential.D ℤ (Localization.AtPrime q) (algebraMap B _ (β i))) = ⊤)
    (hc : Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime q)) (LinearMap.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q))
      + c = Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime q))
        (IsLocalRing.ResidueField (Localization.AtPrime q) ⊗[Localization.AtPrime q]
          Ω[Localization.AtPrime q⁄ℤ])) :
    letI := (MvPolynomial.aeval (R := A) β).toRingHom.toAlgebra
    Algebra.IsEtaleAt (MvPolynomial (Fin c) A) q := by
  have hsp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.span_comp_eq_top_of_sup_eq_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap_surjective q) _ h
  have hfun : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q ∘ fun i => (1 : IsLocalRing.ResidueField (Localization.AtPrime q)) ⊗ₜ[Localization.AtPrime q]
        KaehlerDifferential.D ℤ (Localization.AtPrime q) (algebraMap B _ (β i))) =
      fun i => (1 : IsLocalRing.ResidueField (Localization.AtPrime q)) ⊗ₜ[Localization.AtPrime q]
        KaehlerDifferential.D A (Localization.AtPrime q) (algebraMap B _ (β i)) := by
    funext i
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap_tmul_D q _
  rw [hfun] at hsp
  have e := LinearMap.finrank_range_add_finrank_ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q)
  rw [LinearMap.range_eq_top.mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap_surjective q), finrank_top] at e
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hsp.ge (by simp; omega)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.isEtaleAt_of_residue_basis q β hli hsp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.exists_basicOpen_etale [Algebra.Smooth A B] {c : ℕ} (β : Fin c → B)
    (h : letI := (MvPolynomial.aeval (R := A) β).toRingHom.toAlgebra
      Algebra.IsEtaleAt (MvPolynomial (Fin c) A) q) :
    ∃ U : Set (PrimeSpectrum B), IsOpen U ∧ (⟨q, inferInstance⟩ : PrimeSpectrum B) ∈ U ∧
      ∀ s : B, (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum B)) ⊆ U →
        RingHom.Etale ((algebraMap B (Localization.Away s)).comp
          (MvPolynomial.eval₂Hom (algebraMap A B) β)) := by
  let := (MvPolynomial.aeval (R := A) β).toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin c) A) B := IsScalarTower.of_algebraMap_eq
    (fun x => ((MvPolynomial.aeval (R := A) β).commutes x).symm)
  have : Algebra.FinitePresentation (MvPolynomial (Fin c) A) B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation A _ B
  refine ⟨Algebra.etaleLocus (MvPolynomial (Fin c) A) B, Algebra.isOpen_etaleLocus, h, fun s hs => ?_⟩
  have h1 := (Algebra.basicOpen_subset_etaleLocus_iff_etale (R := MvPolynomial (Fin c) A)).mp hs
  have h2 := RingHom.etale_algebraMap.mpr h1
  rwa [IsScalarTower.algebraMap_eq (MvPolynomial (Fin c) A) B (Localization.Away s)] at h2

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.exists_common_etale_coordinates_ring [Algebra.FiniteType ℤ A] (φa φb : A →+* B) (hsa : φa.Smooth) (hsb : φb.Smooth)
    (q : Ideal B) [q.IsPrime] (hq : q.comap φa = q.comap φb) :
    ∃ (n : ℕ) (β : Fin n → B) (s : B), s ∉ q ∧
      RingHom.Etale ((algebraMap B (Localization.Away s)).comp (MvPolynomial.eval₂Hom φa β)) ∧
      RingHom.Etale ((algebraMap B (Localization.Away s)).comp (MvPolynomial.eval₂Hom φb β)) := by
  classical
  let R := Localization.AtPrime q
  let k := IsLocalRing.ResidueField R
  let M := k ⊗[R] Ω[R⁄ℤ]
  have hfinR : Module.Finite R Ω[R⁄ℤ] := by
    letI := φa.toAlgebra
    haveI : Algebra.Smooth A B := hsa
    haveI : Algebra.FiniteType ℤ B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
    haveI : Algebra.EssFiniteType ℤ R := Algebra.EssFiniteType.comp ℤ B R
    infer_instance
  haveI : FiniteDimensional k M := inferInstance
  let ψ : B →+ M :=
    { toFun := fun x => (1 : k) ⊗ₜ[R] KaehlerDifferential.D ℤ R (algebraMap B R x)
      map_zero' := by simp
      map_add' := fun x y => by simp [tmul_add] }
  have hW : Submodule.span k ((ψ.range : AddSubgroup M) : Set M) = ⊤ := by
    rw [AddMonoidHom.coe_range]
    have hv : Submodule.span R (Set.range fun x : B => KaehlerDifferential.D ℤ R (algebraMap B R x)) = ⊤ := by
      have := KaehlerDifferential.span_range_map_derivation_of_isLocalization (R := ℤ) (S := B) (T := R)
        q.primeCompl
      rwa [show (fun x : B => KaehlerDifferential.D ℤ R (algebraMap B R x)) =
        (KaehlerDifferential.map ℤ ℤ B R ∘ KaehlerDifferential.D ℤ B) from
          funext fun x => (KaehlerDifferential.map_D ℤ ℤ B R x).symm]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.span_one_tmul_eq_top_of_span_eq_top _ hv
  let Na : Submodule k M := (letI := φa.toAlgebra; LinearMap.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q))
  let Nb : Submodule k M := (letI := φb.toAlgebra; LinearMap.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q))
  have hNa : Module.finrank k Na = Module.finrank (q.comap φa).ResidueField
      ((q.comap φa).ResidueField ⊗[A] Ω[A⁄ℤ]) := by
    letI := φa.toAlgebra
    haveI : Algebra.Smooth A B := hsa
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.finrank_ker_residueCotangentMap q (q.comap φa) rfl
  have hNb : Module.finrank k Nb = Module.finrank (q.comap φa).ResidueField
      ((q.comap φa).ResidueField ⊗[A] Ω[A⁄ℤ]) := by
    letI := φb.toAlgebra
    haveI : Algebra.Smooth A B := hsb
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.finrank_ker_residueCotangentMap q (q.comap φa) hq
  have hle : Module.finrank k Na ≤ Module.finrank k M := Submodule.finrank_le _
  obtain ⟨w, hwW, hwa, hwb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.exists_common_complement (ψ.range) hW (Module.finrank k M - Module.finrank k Na)
    Na Nb (by omega) (by omega)
  have hx : ∀ i, ∃ x, ψ x = w i := fun i => AddMonoidHom.mem_range.mp (hwW i)
  let β : Fin _ → B := fun i => (hx i).choose
  have hw : w = fun i => (1 : k) ⊗ₜ[R] KaehlerDifferential.D ℤ R (algebraMap B R (β i)) := by
    funext i
    exact ((hx i).choose_spec).symm
  rw [hw] at hwa hwb
  have Pa : ∃ U : Set (PrimeSpectrum B), IsOpen U ∧ (⟨q, inferInstance⟩ : PrimeSpectrum B) ∈ U ∧
      ∀ s : B, (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum B)) ⊆ U →
        RingHom.Etale ((algebraMap B (Localization.Away s)).comp (MvPolynomial.eval₂Hom φa β)) := by
    letI := φa.toAlgebra
    haveI : Algebra.Smooth A B := hsa
    have e1 : Module.finrank k (LinearMap.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q)) = Module.finrank k Na := rfl
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.exists_basicOpen_etale q β (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.isEtaleAt_of_ker_sup_eq_top q β hwa (by
      change Module.finrank k (LinearMap.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q)) + _ = Module.finrank k M
      omega))
  have Pb : ∃ U : Set (PrimeSpectrum B), IsOpen U ∧ (⟨q, inferInstance⟩ : PrimeSpectrum B) ∈ U ∧
      ∀ s : B, (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum B)) ⊆ U →
        RingHom.Etale ((algebraMap B (Localization.Away s)).comp (MvPolynomial.eval₂Hom φb β)) := by
    letI := φb.toAlgebra
    haveI : Algebra.Smooth A B := hsb
    have e1 : Module.finrank k (LinearMap.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q)) = Module.finrank k Nb := rfl
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.exists_basicOpen_etale q β (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.isEtaleAt_of_ker_sup_eq_top q β hwb (by
      change Module.finrank k (LinearMap.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.residueCotangentMap (A := A) q)) + _ = Module.finrank k M
      omega))
  obtain ⟨Ua, hUa, hqa, Ha⟩ := Pa
  obtain ⟨Ub, hUb, hqb, Hb⟩ := Pb
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hpr, hr⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open (Set.mem_inter hqa hqb) (hUa.inter hUb)
  exact ⟨_, β, r, hpr, Ha r (hr.trans Set.inter_subset_left), Hb r (hr.trans Set.inter_subset_right)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.RingCoordinates
