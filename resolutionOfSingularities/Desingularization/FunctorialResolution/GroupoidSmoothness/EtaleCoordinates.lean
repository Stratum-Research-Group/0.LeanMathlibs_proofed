import Desingularization.FunctorialResolution.GroupoidSmoothness.EtaleChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.IndependentProjections
open TensorProduct KaehlerDifferential

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem etaleAt_aeval_of_independent_differentials [Algebra.Smooth A B] (y : Ideal B) [y.IsPrime] {l : ℕ} (β : Fin l → B)
    (hl : Module.finrank y.ResidueField (y.ResidueField ⊗[B] Ω[B⁄A]) = l)
    (hli : LinearIndependent y.ResidueField
      (fun i => (1 : y.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B (β i))) :
    letI := (MvPolynomial.aeval (R := A) β).toRingHom.toAlgebra
    Algebra.IsEtaleAt (MvPolynomial (Fin l) A) y := by
  letI := (MvPolynomial.aeval (R := A) β).toRingHom.toAlgebra
  haveI : IsScalarTower A (MvPolynomial (Fin l) A) B :=
    IsScalarTower.of_algebraMap_eq fun a => ((MvPolynomial.aeval (R := A) β).commutes a).symm
  haveI : Algebra.FormallySmooth A (Localization.AtPrime y) :=
    Algebra.FormallySmooth.comp A B (Localization.AtPrime y)
  haveI : IsScalarTower A (MvPolynomial (Fin l) A) (Localization.AtPrime y) := inferInstance
  let e₁ : Localization.AtPrime y ⊗[B] Ω[B⁄A] ≃ₗ[Localization.AtPrime y] Ω[Localization.AtPrime y⁄A] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A B (Localization.AtPrime y)
  let e : y.ResidueField ⊗[B] Ω[B⁄A] ≃ₗ[y.ResidueField]
      y.ResidueField ⊗[Localization.AtPrime y] Ω[Localization.AtPrime y⁄A] :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange B (Localization.AtPrime y) y.ResidueField
      y.ResidueField Ω[B⁄A]).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl y.ResidueField y.ResidueField) e₁
  have he : ∀ b : B, e (1 ⊗ₜ KaehlerDifferential.D A B b) =
      1 ⊗ₜ KaehlerDifferential.D A (Localization.AtPrime y) (algebraMap B (Localization.AtPrime y) b) := by
    intro b
    simp [e, e₁, KaehlerDifferential.map_D]
  haveI : Module.Finite (Localization.AtPrime y) Ω[Localization.AtPrime y⁄A] :=
    Module.Finite.equiv e₁
  let v : Fin l → Ω[Localization.AtPrime y⁄A] :=
    fun i => KaehlerDifferential.D A (Localization.AtPrime y) (algebraMap B (Localization.AtPrime y) (β i))
  have hk : Module.finrank y.ResidueField
      (y.ResidueField ⊗[Localization.AtPrime y] Ω[Localization.AtPrime y⁄A]) = l := by
    rw [← e.finrank_eq]; exact hl
  have hli' : LinearIndependent y.ResidueField
      (TensorProduct.mk (Localization.AtPrime y) y.ResidueField Ω[Localization.AtPrime y⁄A] 1 ∘ v) := by
    have hfun : (TensorProduct.mk (Localization.AtPrime y) y.ResidueField Ω[Localization.AtPrime y⁄A] 1 ∘ v) =
        (⇑e ∘ fun i => (1 : y.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B (β i)) := by
      funext i
      simp [v, he]
    rw [hfun]
    exact hli.map' e.toLinearMap e.ker
  let bk := basisOfLinearIndependentOfCardEqFinrank' _ hli' (by rw [hk, Fintype.card_fin])
  have hbk : Function.Bijective (Finsupp.linearCombination y.ResidueField
      (TensorProduct.mk (Localization.AtPrime y) y.ResidueField Ω[Localization.AtPrime y⁄A] 1 ∘ v)) := by
    have h := bk.repr.symm.bijective
    convert h using 1
    funext x
    simp [bk, Module.Basis.repr_symm_apply]
  have hlc : Function.Bijective (Finsupp.linearCombination (Localization.AtPrime y) v) :=
    Module.IsLocalRing.linearCombination_bijective_of_flat v hbk
  let bP := Algebra.TensorProduct.basis (Localization.AtPrime y)
    (KaehlerDifferential.mvPolynomialBasis A (Fin l))
  have hcomp : (KaehlerDifferential.mapBaseChange A (MvPolynomial (Fin l) A) (Localization.AtPrime y)).comp
      bP.repr.symm.toLinearMap = Finsupp.linearCombination (Localization.AtPrime y) v := by
    refine Finsupp.lhom_ext fun i r => ?_
    have hX : KaehlerDifferential.mvPolynomialBasis A (Fin l) i = KaehlerDifferential.D A _ (MvPolynomial.X i) := by
      rw [Module.Basis.apply_eq_iff]; simp
    simp [bP, hX, v, KaehlerDifferential.map_D, IsScalarTower.algebraMap_apply (MvPolynomial (Fin l) A) B
      (Localization.AtPrime y), RingHom.algebraMap_toAlgebra]
  have hbij : Function.Bijective
      (KaehlerDifferential.mapBaseChange A (MvPolynomial (Fin l) A) (Localization.AtPrime y)) := by
    have h2 : ⇑(KaehlerDifferential.mapBaseChange A (MvPolynomial (Fin l) A) (Localization.AtPrime y)) =
        ⇑(Finsupp.linearCombination (Localization.AtPrime y) v) ∘ ⇑bP.repr := by
      funext x
      rw [← hcomp]
      simp
    rw [h2]
    exact hlc.comp bP.repr.bijective
  show Algebra.FormallyEtale (MvPolynomial (Fin l) A) (Localization.AtPrime y)
  rw [Algebra.formallyEtale_iff]
  refine ⟨subsingleton_of_forall_eq 0 fun ω => ?_, subsingleton_of_forall_eq 0 fun x => ?_⟩
  · obtain ⟨η, rfl⟩ := KaehlerDifferential.map_surjective A (MvPolynomial (Fin l) A) (Localization.AtPrime y) ω
    obtain ⟨z, rfl⟩ := hbij.2 η
    exact (KaehlerDifferential.exact_mapBaseChange_map A _ _).apply_apply_eq_zero z
  · have h0 : Algebra.H1Cotangent.δ A (MvPolynomial (Fin l) A) (Localization.AtPrime y) x = 0 := by
      apply hbij.1
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange A _ _).apply_apply_eq_zero x
    obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ A (MvPolynomial (Fin l) A) (Localization.AtPrime y) x).mp h0
    rw [Subsingleton.elim w 0, map_zero]

end

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem exists_open_etale_of_independent_differentials [Algebra.Smooth A B] (y : Ideal B) [y.IsPrime] {l : ℕ} (β : Fin l → B)
    (hl : Module.finrank y.ResidueField (y.ResidueField ⊗[B] Ω[B⁄A]) = l)
    (hli : LinearIndependent y.ResidueField
      (fun i => (1 : y.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B (β i))) :
    ∃ U : Set (PrimeSpectrum B), IsOpen U ∧ (⟨y, inferInstance⟩ : PrimeSpectrum B) ∈ U ∧
      ∀ h : B, (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum B)) ⊆ U →
        ((algebraMap B (Localization.Away h)).comp (MvPolynomial.eval₂Hom (algebraMap A B) β)).Etale := by
  letI := (MvPolynomial.aeval (R := A) β).toRingHom.toAlgebra
  haveI : IsScalarTower A (MvPolynomial (Fin l) A) B :=
    IsScalarTower.of_algebraMap_eq fun a => ((MvPolynomial.aeval (R := A) β).commutes a).symm
  have hy : Algebra.IsEtaleAt (MvPolynomial (Fin l) A) y :=
    etaleAt_aeval_of_independent_differentials y β hl hli
  haveI : Algebra.FinitePresentation (MvPolynomial (Fin l) A) B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation A (MvPolynomial (Fin l) A) B
  refine ⟨Algebra.etaleLocus (MvPolynomial (Fin l) A) B, Algebra.isOpen_etaleLocus, hy, fun h hU => ?_⟩
  have H : Algebra.Etale (MvPolynomial (Fin l) A) (Localization.Away h) :=
    Algebra.basicOpen_subset_etaleLocus_iff_etale.mp hU
  have hf : (algebraMap B (Localization.Away h)).comp (MvPolynomial.eval₂Hom (algebraMap A B) β) =
      algebraMap (MvPolynomial (Fin l) A) (Localization.Away h) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin l) A) B (Localization.Away h)]
    rfl
  rw [hf]
  exact RingHom.etale_algebraMap.mpr H

end

theorem exists_etale_coordinates_of_smooth (k : Type u) [Field k] {A B : Type u} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] (f : A →+* B) (hfk : f.comp (algebraMap k A) = algebraMap k B) (hf : f.Smooth)
    (y : Ideal B) [y.IsPrime] (l : ℕ)
    (hl : (letI := f.toAlgebra
      Module.finrank y.ResidueField (y.ResidueField ⊗[B] KaehlerDifferential A B) = l)) :
    ∃ q : y.ResidueField ⊗[B] Ω[B⁄k] →ₗ[y.ResidueField] (Fin l → y.ResidueField),
      Function.Surjective q ∧ ∀ β : Fin l → B,
        LinearIndependent y.ResidueField (fun i => q (1 ⊗ₜ KaehlerDifferential.D k B (β i))) →
        ∃ U : Set (PrimeSpectrum B), IsOpen U ∧ (⟨y, inferInstance⟩ : PrimeSpectrum B) ∈ U ∧
          ∀ h : B, (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum B)) ⊆ U →
            ((algebraMap B (Localization.Away h)).comp (MvPolynomial.eval₂Hom f β)).Etale := by
  letI := f.toAlgebra
  haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hfk x).symm
  haveI : Algebra.Smooth A B := hf
  haveI : Module.Finite y.ResidueField (y.ResidueField ⊗[B] Ω[B⁄A]) := inferInstance
  let E := (Module.finBasisOfFinrankEq y.ResidueField (y.ResidueField ⊗[B] Ω[B⁄A]) hl).equivFun
  let π := (KaehlerDifferential.map k A B B).baseChange y.ResidueField
  have hπ : Function.Surjective π := by
    have h := LinearMap.lTensor_surjective y.ResidueField (KaehlerDifferential.map_surjective k A B)
    rwa [← LinearMap.baseChange_eq_ltensor] at h
  refine ⟨E.toLinearMap ∘ₗ π, E.surjective.comp hπ, fun β hβ => ?_⟩
  have hli : LinearIndependent y.ResidueField
      (fun i => (1 : y.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B (β i)) := by
    have h2 : (fun i => (E.toLinearMap ∘ₗ π) (1 ⊗ₜ KaehlerDifferential.D k B (β i))) =
        ⇑E ∘ fun i => (1 : y.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B (β i) := by
      funext i
      simp [π, KaehlerDifferential.map_D]
    rw [h2] at hβ
    exact hβ.of_comp
  exact exists_open_etale_of_independent_differentials y β hl hli

theorem exists_etale_coordinates : ExistsCommonEtaleCoordinates := by
  unfold ExistsCommonEtaleCoordinates
  intro k _ _ A B _ _ _ _ _ _ a b ha hb y _ l hla hlb _
  obtain ⟨qa, hqa, Ha⟩ := exists_etale_coordinates_of_smooth k (a : A →+* B) a.comp_algebraMap ha y l hla
  obtain ⟨qb, hqb, Hb⟩ := exists_etale_coordinates_of_smooth k (b : A →+* B) b.comp_algebraMap hb y l hlb
  let g : B →+ y.ResidueField ⊗[B] Ω[B⁄k] :=
    { toFun := fun x => (1 : y.ResidueField) ⊗ₜ[B] KaehlerDifferential.D k B x
      map_zero' := by simp
      map_add' := fun x z => by simp [TensorProduct.tmul_add] }
  have key : ∀ ω : Ω[B⁄k], ∀ c : y.ResidueField,
      c ⊗ₜ[B] ω ∈ Submodule.span y.ResidueField (g.range : Set (y.ResidueField ⊗[B] Ω[B⁄k])) := by
    intro ω
    have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D k B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b', rfl⟩ := hx
      intro c
      have hc : c ⊗ₜ[B] KaehlerDifferential.D k B b' = c • g b' := by
        simp [g, TensorProduct.smul_tmul']
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b', rfl⟩)
    | zero => intro c; simp
    | add x z _ _ hx hz => intro c; rw [TensorProduct.tmul_add]; exact add_mem (hx c) (hz c)
    | smul r x _ hx => intro c; rw [← TensorProduct.smul_tmul]; exact hx _
  have hspan : Submodule.span y.ResidueField (g.range : Set (y.ResidueField ⊗[B] Ω[B⁄k])) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    clear ‹x ∈ ⊤›
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x z hx hz => exact add_mem hx hz
    | tmul c ω => exact key ω c
  obtain ⟨d, hdD, hda, hdb⟩ :=
    exists_family_linearIndependent_projections g.range hspan l qa qb hqa hqb l le_rfl
  choose β hβ using fun i => AddMonoidHom.mem_range.mp (hdD i)
  have hdβ : ∀ i, d i = (1 : y.ResidueField) ⊗ₜ[B] KaehlerDifferential.D k B (β i) := fun i => (hβ i).symm
  have hda' : LinearIndependent y.ResidueField
      (fun i => qa ((1 : y.ResidueField) ⊗ₜ[B] KaehlerDifferential.D k B (β i))) := by
    simpa only [hdβ] using hda
  have hdb' : LinearIndependent y.ResidueField
      (fun i => qb ((1 : y.ResidueField) ⊗ₜ[B] KaehlerDifferential.D k B (β i))) := by
    simpa only [hdβ] using hdb
  obtain ⟨Ua, hUa, hyUa, HUa⟩ := Ha β hda'
  obtain ⟨Ub, hUb, hyUb, HUb⟩ := Hb β hdb'
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hpr, hr⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open (Set.mem_inter hyUa hyUb) (hUa.inter hUb)
  exact ⟨β, r, hpr, HUa r (hr.trans Set.inter_subset_left), HUb r (hr.trans Set.inter_subset_right)⟩

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
