import Desingularization.FunctorialResolution.FormalTubes.ChartGenerators
import Desingularization.FunctorialResolution.RegularityAndDifferentials.FreeDifferentials
import Desingularization.FunctorialResolution.DifferentialsUnderSmoothMaps
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothCovers

open Desingularization.FunctorialResolution.FormalTubes TensorProduct

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

noncomputable def tensorAwayEquiv (j : A) :
    B ⊗[A] Localization.Away j ≃ₐ[B] Localization.Away (algebraMap A B j) :=
  haveI : IsLocalization.Away (algebraMap A B j) (B ⊗[A] Localization.Away j) := by
    have := IsLocalization.tensor (S := B) (A := Localization.Away j) (M := Submonoid.powers j)
    rwa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at this
  IsLocalization.algEquiv (Submonoid.powers (algebraMap A B j)) _ _

private theorem one_tmul_algebraMap_eq (j a : A) :
    (1 : B) ⊗ₜ[A] algebraMap A (Localization.Away j) a =
      algebraMap B (B ⊗[A] Localization.Away j) (algebraMap A B a) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Algebra.algebraMap_eq_smul_one (A := Localization.Away j), Algebra.algebraMap_eq_smul_one (A := B),
    TensorProduct.smul_tmul]

theorem tensorAwayEquiv_algebraMap (j a : A) :
    tensorAwayEquiv (B := B) j (1 ⊗ₜ algebraMap A (Localization.Away j) a) =
      algebraMap B (Localization.Away (algebraMap A B j)) (algebraMap A B a) := by
  rw [one_tmul_algebraMap_eq, AlgEquiv.commutes]

theorem tensorAwayEquiv_inv (j : A) :
    tensorAwayEquiv (B := B) j (1 ⊗ₜ IsLocalization.Away.invSelf j) = IsLocalization.Away.invSelf (algebraMap A B j) := by
  have hu : IsUnit (algebraMap B (Localization.Away (algebraMap A B j)) (algebraMap A B j)) :=
    IsLocalization.Away.algebraMap_isUnit _
  apply hu.mul_right_cancel
  calc tensorAwayEquiv (B := B) j (1 ⊗ₜ IsLocalization.Away.invSelf j) *
        algebraMap B (Localization.Away (algebraMap A B j)) (algebraMap A B j)
      = tensorAwayEquiv (B := B) j (1 ⊗ₜ IsLocalization.Away.invSelf j) *
          tensorAwayEquiv (B := B) j (1 ⊗ₜ algebraMap A (Localization.Away j) j) := by
        rw [tensorAwayEquiv_algebraMap]
    _ = tensorAwayEquiv (B := B) j 1 := by
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm,
          IsLocalization.Away.mul_invSelf, Algebra.TensorProduct.one_def]
    _ = IsLocalization.Away.invSelf (algebraMap A B j) *
          algebraMap B (Localization.Away (algebraMap A B j)) (algebraMap A B j) := by
        rw [map_one, mul_comm, IsLocalization.Away.mul_invSelf]

noncomputable def awayBaseChange (j : A) : Localization.Away j →ₐ[A] Localization.Away (algebraMap A B j) :=
  ((tensorAwayEquiv (B := B) j).toAlgHom.restrictScalars A).comp Algebra.TensorProduct.includeRight

theorem awayBaseChange_apply (j : A) (x : Localization.Away j) : awayBaseChange (B := B) j x = tensorAwayEquiv j (1 ⊗ₜ x) := rfl

theorem awayBaseChange_generator (j a : A) :
    awayBaseChange (B := B) j (algebraMap A (Localization.Away j) a * IsLocalization.Away.invSelf j) =
      algebraMap B _ (algebraMap A B a) * IsLocalization.Away.invSelf (algebraMap A B j) := by
  rw [map_mul, awayBaseChange_apply, awayBaseChange_apply, tensorAwayEquiv_algebraMap,
    tensorAwayEquiv_inv]

variable (K : Ideal A) (j : A)

theorem awayBaseChange_mem (c : blowupChart K j) :
    awayBaseChange (B := B) j c ∈ blowupChart (K.map (algebraMap A B)) (algebraMap A B j) := by
  have hle : Algebra.adjoin A {x | ∃ a ∈ K, x = algebraMap A (Localization.Away j) a * IsLocalization.Away.invSelf j} ≤
      ((blowupChart (K.map (algebraMap A B)) (algebraMap A B j)).restrictScalars A).comap (awayBaseChange (B := B) j) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    show awayBaseChange (B := B) j (_ * _) ∈ blowupChart (K.map (algebraMap A B)) (algebraMap A B j)
    rw [awayBaseChange_generator]
    exact generator_mem_blowupChart _ (Ideal.mem_map_of_mem _ ha)
  exact hle (by simpa only [blowupChart.eq_1] using c.2)

noncomputable def tensorBlowupChartToAway : B ⊗[A] blowupChart K j →ₐ[B] Localization.Away (algebraMap A B j) :=
  (tensorAwayEquiv (B := B) j).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id B B) (blowupChart K j).val)

theorem tensorBlowupChartToAway_tmul (b : B) (c : blowupChart K j) :
    tensorBlowupChartToAway K j (b ⊗ₜ c) = algebraMap B _ b * awayBaseChange (B := B) j c := by
  unfold tensorBlowupChartToAway
  rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.coe_val,
    awayBaseChange_apply, ← Algebra.smul_def]
  show tensorAwayEquiv (B := B) j (b ⊗ₜ[A] (c : Localization.Away j)) = _
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem tensorBlowupChartToAway_injective [Module.Flat A B] : Function.Injective (tensorBlowupChartToAway (B := B) K j) := by
  have h1 : ∀ x, (Algebra.TensorProduct.map (AlgHom.id B B) (blowupChart K j).val) x =
      LinearMap.lTensor B (blowupChart K j).val.toLinearMap x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  intro x y hxy
  unfold tensorBlowupChartToAway at hxy
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at hxy
  have h2 := (tensorAwayEquiv (B := B) j).injective hxy
  rw [h1, h1] at h2
  exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective h2

theorem tensorBlowupChartToAway_range : (tensorBlowupChartToAway (B := B) K j).range = blowupChart (K.map (algebraMap A B)) (algebraMap A B j) := by
  apply le_antisymm
  · have key : ∀ x, tensorBlowupChartToAway K j x ∈
        blowupChart (K.map (algebraMap A B)) (algebraMap A B j) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | tmul b c =>
          rw [tensorBlowupChartToAway_tmul]
          exact mul_mem (Subalgebra.algebraMap_mem _ b) (awayBaseChange_mem K j c)
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    intro y hy
    obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).mp hy
    exact key x
  · rw [blowupChart.eq_1, Algebra.adjoin_le_iff]
    rintro _ ⟨b', hb', rfl⟩
    unfold Ideal.map at hb'
    induction hb' using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        refine ⟨1 ⊗ₜ ⟨_, generator_mem_blowupChart K ha⟩, ?_⟩
        change tensorBlowupChartToAway K j (1 ⊗ₜ _) = _
        rw [tensorBlowupChartToAway_tmul, map_one, one_mul]
        exact awayBaseChange_generator j a
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
    | smul r x _ hx =>
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact mul_mem (Subalgebra.algebraMap_mem _ r) hx

noncomputable def blowupChartBaseChangeEquiv [Module.Flat A B] :
    B ⊗[A] blowupChart K j ≃ₐ[B] blowupChart (K.map (algebraMap A B)) (algebraMap A B j) :=
  (AlgEquiv.ofInjective _ (tensorBlowupChartToAway_injective K j)).trans (Subalgebra.equivOfEq _ _ (tensorBlowupChartToAway_range K j))

theorem blowupChartBaseChangeEquiv_tmul [Module.Flat A B] (c : blowupChart K j) :
    (blowupChartBaseChangeEquiv (B := B) K j (1 ⊗ₜ c) : Localization.Away (algebraMap A B j)) = awayBaseChange j c := by
  show tensorBlowupChartToAway K j (1 ⊗ₜ c) = _
  rw [tensorBlowupChartToAway_tmul, map_one, one_mul]

end

theorem regularOver_of_smooth {k : Type u} [Field k] [PerfectField k] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [IsReduced A] [Algebra.FiniteType k A]
    [IsReduced B] [Algebra.Smooth A B] (K : Ideal A) (t : A) (h : RegularOverParameter K t) :
    RegularOverParameter (K.map (algebraMap A B)) (algebraMap A B t) := by
  classical
  have : Module.Flat A B := Algebra.Smooth.flat A B
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine regularOver_of_span _ _ (algebraMap A B '' K) rfl ?_
  rintro _ ⟨a, ha, rfl⟩ Q hQ
  have hCft : Algebra.FiniteType A (blowupChart K a) := by
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian K : K.FG)
    rw [← Subalgebra.fg_iff_finiteType]
    refine ⟨s.image (fun g => algebraMap A (Localization.Away a) g * IsLocalization.Away.invSelf a), ?_⟩
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      simp only [Finset.coe_image, Set.mem_image] at hx
      obtain ⟨g, hg, rfl⟩ := hx
      exact generator_mem_blowupChart K (by rw [← hs]; exact Submodule.subset_span hg)
    · rw [blowupChart.eq_1, Algebra.adjoin_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      rw [← hs] at hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      | zero => rw [map_zero, zero_mul]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
      | smul r x _ hx =>
          rw [smul_eq_mul, map_mul, mul_assoc]
          exact mul_mem (Subalgebra.algebraMap_mem _ r) hx
  have : Algebra.FiniteType k (blowupChart K a) := Algebra.FiniteType.trans (S := A) inferInstance hCft
  have : IsReduced (blowupChart K a) :=
    isReduced_of_injective (blowupChart K a).val Subtype.val_injective
  have : IsReduced (blowupChart (K.map (algebraMap A B)) (algebraMap A B a)) :=
    isReduced_of_injective (blowupChart (K.map (algebraMap A B)) (algebraMap A B a)).val Subtype.val_injective
  let e : (blowupChart K a) ⊗[A] B ≃+* blowupChart (K.map (algebraMap A B)) (algebraMap A B a) :=
    (Algebra.TensorProduct.comm A (blowupChart K a) B).toRingEquiv.trans
      (blowupChartBaseChangeEquiv (B := B) K a).toRingEquiv
  have : IsReduced ((blowupChart K a) ⊗[A] B) := isReduced_of_injective e e.injective
  have : Algebra.FiniteType k ((blowupChart K a) ⊗[A] B) :=
    Algebra.FiniteType.trans (S := blowupChart K a) inferInstance inferInstance
  have hval : e (algebraMap (blowupChart K a) ((blowupChart K a) ⊗[A] B) (algebraMap A (blowupChart K a) t)) =
      algebraMap B (blowupChart (K.map (algebraMap A B)) (algebraMap A B a)) (algebraMap A B t) := by
    apply Subtype.ext
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    show ((blowupChartBaseChangeEquiv (B := B) K a) (Algebra.TensorProduct.comm A (blowupChart K a) B
      (algebraMap A (blowupChart K a) t ⊗ₜ 1)) : Localization.Away (algebraMap A B a)) = _
    rw [Algebra.TensorProduct.comm_tmul, blowupChartBaseChangeEquiv_tmul, Subalgebra.coe_algebraMap,
      Subalgebra.coe_algebraMap, AlgHom.commutes]
    exact IsScalarTower.algebraMap_apply A B _ t
  let q : Ideal ((blowupChart K a) ⊗[A] B) := Q.asIdeal.comap e
  have hq : q.IsPrime := Ideal.comap_isPrime _ _
  have hP : algebraMap A (blowupChart K a) t ∈
      q.comap (algebraMap (blowupChart K a) ((blowupChart K a) ⊗[A] B)) := by
    show e (algebraMap (blowupChart K a) _ (algebraMap A (blowupChart K a) t)) ∈ Q.asIdeal
    rw [hval]
    exact hQ
  have hreg := h a ha ⟨q.comap (algebraMap (blowupChart K a) ((blowupChart K a) ⊗[A] B)),
    Ideal.comap_isPrime _ _⟩ hP
  have hfree := RegularityAndDifferentials.free_differentials_of_regular k (blowupChart K a) _ hreg
  have hfreeD := (free_differentials_smooth_ascent k (blowupChart K a) ((blowupChart K a) ⊗[A] B)
    q).mpr hfree
  have hregD := RegularityAndDifferentials.isRegularLocalRing_of_free_differentials k ((blowupChart K a) ⊗[A] B) _ hfreeD
  refine IsRegularLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
    (M := q.primeCompl) (T := Q.asIdeal.primeCompl) (Localization.AtPrime q) (Localization.AtPrime Q.asIdeal) e ?_)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    refine ⟨e.symm y, ?_, ?_⟩
    · show e (e.symm y) ∉ Q.asIdeal
      rwa [RingEquiv.apply_symm_apply]
    · exact e.apply_symm_apply y

end Desingularization.FunctorialResolution.JetTubes.SmoothCovers
