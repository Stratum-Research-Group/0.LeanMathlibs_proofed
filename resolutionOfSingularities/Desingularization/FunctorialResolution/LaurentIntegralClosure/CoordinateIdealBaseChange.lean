import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfIntegralClosure
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.CanonicalBodiesAndHomogeneousIdeals
import Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfNormalizedBlowups
import Desingularization.FunctorialResolution.LaurentIntegralClosure.FlatBaseChangeOfCoefficients
import Desingularization.FunctorialResolution.LaurentIntegralClosure.LaurentTensorHomomorphisms
import Desingularization.FunctorialResolution.LaurentIntegralClosure.SubalgebraTensorHomomorphisms
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.ReducednessOfSmoothAlgebras
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentIntegralClosure.CoordinateIdealBaseChange
universe u

section

open AlgebraicGeometry TensorProduct

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

section

section

variable {A : Type u} [CommRing A] {A'' : Type u} [CommRing A''] [Algebra A A''] [Module.Flat A A'']

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mem_range_rTensor_comap_of_mem_range {P M : Type u} [AddCommGroup P] [AddCommGroup M] [Module A P] [Module A M]
    (f : P →ₗ[A] M) (N : Submodule A M) (p : P ⊗[A] A'')
    (hp : f.rTensor A'' p ∈ LinearMap.range (N.subtype.rTensor A'')) :
    p ∈ LinearMap.range ((N.comap f).subtype.rTensor A'') := by
  have hex : Function.Exact (N.comap f).subtype (N.mkQ ∘ₗ f) := by
    intro x
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.coe_subtype, Subtype.range_coe_subtype, Set.mem_ofPred_eq, Submodule.mem_comap]
  have h0 : N.mkQ ∘ₗ N.subtype = 0 := by
    ext x
    simp
  refine LinearMap.mem_range.mpr ((Module.Flat.rTensor_exact A'' hex p).mp ?_)
  refine (LinearMap.mem_range.mp hp).elim fun q hq => ?_
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, ← hq, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h0,
    LinearMap.rTensor_zero, LinearMap.zero_apply]

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorProductMap_id_eq_rTensor {P Q : Type u} [CommRing P] [CommRing Q] [Algebra A P] [Algebra A Q] (f : P →ₐ[A] Q)
    (z : P ⊗[A] A'') : Algebra.TensorProduct.map f (AlgHom.id A A'') z = f.toLinearMap.rTensor A'' z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul x y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mem_range_rTensor_radical_of_pow_mem [Algebra.Smooth A A''] {S : Type u} [CommRing S] [Algebra A S] (J : Ideal S)
    (N' : Submodule A S) (hN' : ∀ x ∈ N', x ∈ J) (G : S ⊗[A] A'') (N : ℕ)
    (hG : G ^ N ∈ LinearMap.range (N'.subtype.rTensor A'')) :
    G ∈ LinearMap.range ((J.radical.restrictScalars A).subtype.rTensor A'') := by
  let I := J.radical
  have hred : IsReduced (S ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp (Ideal.radical_isRadical J)
  have hred2 : IsReduced ((S ⧸ I) ⊗[A] A'') := _root_.Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.isReduced_of_smooth (A := S ⧸ I)
  let q : S →ₐ[A] S ⧸ I := Ideal.Quotient.mkₐ A I
  let Q := Algebra.TensorProduct.map q (AlgHom.id A A'')
  have hQ0 : ∀ w, Q (N'.subtype.rTensor A'' w) = 0 := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul x y =>
      show q (x : S) ⊗ₜ y = 0
      rw [show q (x : S) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical (hN' x x.2)), zero_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  have hQG : Q G = 0 := by
    refine IsReduced.eq_zero _ ⟨N, ?_⟩
    rw [← map_pow]
    refine (LinearMap.mem_range.mp hG).elim fun w hw => ?_
    rw [← hw]
    exact hQ0 w
  have hex : Function.Exact (I.restrictScalars A).subtype q.toLinearMap := by
    intro x
    show q x = 0 ↔ _
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    simp only [Submodule.coe_subtype, Subtype.range_coe_subtype, Set.mem_ofPred_eq, Submodule.restrictScalars_mem]
  refine LinearMap.mem_range.mpr ((Module.Flat.rTensor_exact A'' hex G).mp ?_)
  rw [← _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorProductMap_id_eq_rTensor]
  exact hQG

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_submodule_of_pow_eq_mul_tmul [Algebra.Smooth A A''] {L : Type u} [CommRing L] [Algebra A L] (R S : Subalgebra A L) (hRS : R ≤ S)
    (u : L) (GR : R ⊗[A] A'') (H : S ⊗[A] A'') (N : ℕ)
    (h : (Algebra.TensorProduct.map R.val (AlgHom.id A A'') GR) ^ N =
      (u ⊗ₜ 1) * Algebra.TensorProduct.map S.val (AlgHom.id A A'') H) :
    ∃ T : Submodule A R, (∀ x ∈ T, ∃ n : ℕ, ∃ t ∈ S, (x : L) ^ (n + 1) = u * t) ∧
      GR ∈ LinearMap.range (T.subtype.rTensor A'') := by
  let J : Ideal S :=
    { carrier := {s | ∃ t ∈ S, (s : L) = u * t}
      add_mem' := fun {a b} ha hb => ha.elim fun t ht => hb.elim fun t' ht' =>
        ⟨t + t', add_mem ht.1 ht'.1, by rw [Subalgebra.coe_add, ht.2, ht'.2, mul_add]⟩
      zero_mem' := ⟨0, zero_mem _, by rw [ZeroMemClass.coe_zero, mul_zero]⟩
      smul_mem' := fun c {a} ha => ha.elim fun t ht =>
        ⟨c * t, mul_mem c.2 ht.1, by rw [smul_eq_mul, Subalgebra.coe_mul, ht.2, mul_left_comm]⟩ }
  let U : Submodule A L := Submodule.map (LinearMap.mulLeft A u) (Subalgebra.toSubmodule S)
  let Gs := Algebra.TensorProduct.map (Subalgebra.inclusion hRS) (AlgHom.id A A'') GR
  have hGs' : ∀ w : R ⊗[A] A'', Algebra.TensorProduct.map S.val (AlgHom.id A A'')
      (Algebra.TensorProduct.map (Subalgebra.inclusion hRS) (AlgHom.id A A'') w) =
        Algebra.TensorProduct.map R.val (AlgHom.id A A'') w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul x y => rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hGs : Algebra.TensorProduct.map S.val (AlgHom.id A A'') Gs = Algebra.TensorProduct.map R.val (AlgHom.id A A'') GR :=
    hGs' GR
  have hU : ∀ w, (u ⊗ₜ (1 : A'')) * Algebra.TensorProduct.map S.val (AlgHom.id A A'') w ∈
      LinearMap.range (U.subtype.rTensor A'') := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero]; exact zero_mem _
    | tmul x y =>
      refine ⟨(⟨u * x, x, x.2, rfl⟩ : U) ⊗ₜ y, ?_⟩
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
    | add x y hx hy => rw [map_add, mul_add]; exact add_mem hx hy
  have h1 : S.val.toLinearMap.rTensor A'' (Gs ^ N) ∈ LinearMap.range (U.subtype.rTensor A'') := by
    rw [← _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorProductMap_id_eq_rTensor, map_pow, hGs, h]
    exact hU H
  have h2 := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mem_range_rTensor_comap_of_mem_range _ _ _ h1
  have h3 := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mem_range_rTensor_radical_of_pow_mem J (U.comap S.val.toLinearMap)
    (fun x hx => hx.elim fun t ht => ⟨t, ht.1, ht.2.symm⟩) Gs N h2
  have h3' : (Subalgebra.inclusion hRS).toLinearMap.rTensor A'' GR ∈
      LinearMap.range ((J.radical.restrictScalars A).subtype.rTensor A'') := by
    rw [← _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorProductMap_id_eq_rTensor]
    exact h3
  refine ⟨(J.radical.restrictScalars A).comap (Subalgebra.inclusion hRS).toLinearMap, fun x hx => ?_,
    _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mem_range_rTensor_comap_of_mem_range _ _ _ h3'⟩
  refine (hx : Subalgebra.inclusion hRS x ∈ J.radical).elim fun n hn => ?_
  have hn' : (Subalgebra.inclusion hRS x) ^ (n + 1) ∈ J := by
    rw [pow_succ]
    exact J.mul_mem_right _ hn
  refine hn'.elim fun t ht => ⟨n, t, ht.1, ?_⟩
  rw [← ht.2]
  rfl

end

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {K : Type u} [Field K] [Algebra A K] [IsFractionRing A K]
  {K' : Type u} [Field K'] [Algebra k K] [Algebra k K'] (φ : K →+* K') {A'' : Type u} [CommRing A''] [Algebra A A'']
  (j : A'' →+* K') (hj : ∀ a : A, φ (algebraMap A K a) = j (algebraMap A A'' a)) (r : ℕ)

include hj in
set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coordinateIdeal_baseChange_le_span_map [Algebra.Smooth A A''] (hji : Function.Injective j) (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hB1 : ∀ b ∈ B, ∃ y : A'', j y = b) (hB2 : ∀ y : A'', AddMonoidAlgebra.single 0 (j y) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)
    (hk : ∀ c : k, ∃ y : A'', algebraMap k K' c = j y)
    (hR : ∀ x : A, AddMonoidAlgebra.single 0 (algebraMap A K x) ∈ R) (D : Fin r) (cπ : K) (nπ : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (φ cπ) nπ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)
      (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' ((fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ : Set R))) := by
  classical
  let RA : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := { R.toSubsemiring with algebraMap_mem' := hR }
  have hRoff : ∀ x ∈ R, x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  let SA : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
    { (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ).toSubsemiring with algebraMap_mem' := fun x => hRoff _ (hR x) }
  have hRS : RA ≤ SA := fun x hx => hRoff x hx
  have h1 : ∀ (P : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (y : A''),
      _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r P (1 ⊗ₜ y) = AddMonoidAlgebra.single 0 (j y) := fun P y => by
    rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom_tmul, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_tmul, OneMemClass.coe_one, map_one, one_mul]
  have hx1 : ∀ (P : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (x : P),
      _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r P (x ⊗ₜ 1) = AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ x := fun P x => by
    rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom_tmul, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_tmul, map_one, ← AddMonoidAlgebra.one_def, mul_one]
  have hkP : ∀ (P : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : k), algebraMap k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) c ∈ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r P).range :=
    fun P c => (hk c).elim fun y hy => ⟨1 ⊗ₜ y, (h1 P y).trans (congrArg (AddMonoidAlgebra.single 0) hy.symm)⟩
  have hle : ∀ P : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), (∀ x ∈ R, x ∈ P) → ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R, z ∈ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r P).range := by
    intro P hP z hz
    have hs : z ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R).toSubring := hz
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart at hs
    rw [Algebra.adjoin_eq_ring_closure] at hs
    refine Subring.closure_le.mpr ?_ hs
    rintro g (⟨c, rfl⟩ | (⟨x, hx, rfl⟩ | ⟨b, hb, rfl⟩))
    · exact hkP P c
    · exact ⟨⟨x, hP x hx⟩ ⊗ₜ 1, (hx1 P _).trans (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ x).symm⟩
    · exact (hB1 b hb).elim fun y hy => ⟨1 ⊗ₜ y, (h1 P y).trans (congrArg (AddMonoidAlgebra.single 0) hy)⟩
  have hoff : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (φ cπ) nπ, z ∈ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r SA).range := by
    intro z hz
    have hs : z ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (φ cπ) nπ).toSubring := hz
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted at hs
    rw [Algebra.adjoin_eq_ring_closure] at hs
    refine Subring.closure_le.mpr ?_ hs
    rintro g (⟨c, rfl⟩ | (hg | hg))
    · exact hkP SA c
    · exact hle SA (fun x hx => hRoff x hx) g hg
    · rw [Set.mem_singleton_iff.mp hg, ← _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_monomialInverse]
      exact ⟨⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ, Algebra.subset_adjoin (Or.inr rfl)⟩ ⊗ₜ 1, hx1 SA _⟩
  have hu : _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom φ j hj r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ⊗ₜ 1) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D := by
    rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_tmul, map_one, ← AddMonoidAlgebra.one_def, mul_one, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, AddMonoidAlgebra.mapRingHom_single, map_one]
  let Gset := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' ((fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ : Set R))
  let Spn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) := {v | ∃ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) Gset, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = v}
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal, Ideal.span_le]
  rintro g' ⟨N, h, hh, hgN, hN⟩
  obtain ⟨GR, hGR⟩ := hle RA (fun x hx => hx) g' g'.2
  obtain ⟨H, hH⟩ := hoff h hh
  have heq : (Algebra.TensorProduct.map RA.val (AlgHom.id A A'') GR) ^ N =
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ⊗ₜ 1) * Algebra.TensorProduct.map SA.val (AlgHom.id A A'') H := by
    refine _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_injective φ j hj r hji ?_
    rw [map_pow, map_mul, hu]
    exact (congrArg (· ^ N) hGR).trans (hgN.trans (congrArg (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * ·) hH.symm))
  obtain ⟨T, hT, hmem⟩ := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_submodule_of_pow_eq_mul_tmul RA SA hRS (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D) GR H N heq
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hmem
  have hall : ∀ w : T ⊗[A] A'', _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r RA (T.subtype.rTensor A'' w) ∈ Spn := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero =>
      refine ⟨0, zero_mem _, ?_⟩
      rw [(T.subtype.rTensor A'').map_zero,
        RingHom.map_zero (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r RA)]
      rfl
    | add x y hx hy =>
      obtain ⟨x1, hx1', hx2⟩ := hx
      obtain ⟨y1, hy1, hy2⟩ := hy
      exact ⟨x1 + y1, add_mem hx1' hy1, by rw [map_add, map_add, ← hx2, ← hy2]; rfl⟩
    | tmul x y =>
      obtain ⟨n, t, ht, hxt⟩ := hT x x.2
      have hxR : ((x : RA) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := (x : RA).2
      have hI : (⟨_, hxR⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ := Ideal.subset_span ⟨n + 1, t, ht, hxt, Nat.succ_pos n⟩
      have hmb : AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ ((x : RA) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R :=
        Algebra.subset_adjoin (Or.inl ⟨_, hxR, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ _⟩)
      have hsp : (⟨_, hmb⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) Gset :=
        Ideal.subset_span ⟨_, ⟨_, hI, rfl⟩, rfl⟩
      refine ⟨_, Ideal.mul_mem_right (⟨_, hB2 y⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) _ hsp, ?_⟩
      show AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ ((x : RA) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single 0 (j y) =
        _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom φ j hj r (((x : RA) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ⊗ₜ y)
      rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_tmul]
  obtain ⟨x, hx, hxg⟩ := (hw ▸ hall w : _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r RA GR ∈ Spn)
  have : x = g' := Subtype.ext (hxg.trans hGR)
  exact this ▸ hx

end

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coordinateIdeal_baseChange_le_of_smooth {k A A' : Type u} [Field k] [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A']
    [Algebra k (FractionRing A)] [Algebra k (FractionRing A')]
    (hk : ∀ c : k, ∃ y : A', algebraMap k (FractionRing A') c = algebraMap A' _ y)
    (f : A →+* A') (hf : f.Smooth) (φ : FractionRing A →+* FractionRing A')
    (hφ : ∀ x, φ (algebraMap A _ x) = algebraMap A' _ (f x)) (a : A') (ha : a ≠ 0) (r : ℕ)
    (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hR : ∀ x : A, AddMonoidAlgebra.single 0 (algebraMap A (FractionRing A) x) ∈ R) (D : Fin r)
    (cπ : FractionRing A) (nπ : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}) R)
        (φ cπ) nπ ≤
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}) R)
        (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ ''
          ((fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ : Set R))) := by
  let A'' := Localization.Away a
  let _ : Algebra A A'' := ((algebraMap A' A'').comp f).toAlgebra
  have hsm : Algebra.Smooth A A'' := hf.comp (RingHom.Smooth.holdsForLocalizationAway (Localization.Away a) a)
  have hu : IsUnit (algebraMap A' (FractionRing A') a) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A' _)).mpr ha)
  let j : A'' →+* FractionRing A' := IsLocalization.Away.lift a hu
  have hjA : ∀ y : A', j (algebraMap A' A'' y) = algebraMap A' _ y := IsLocalization.Away.lift_eq a hu
  have hj : ∀ x : A, φ (algebraMap A _ x) = j (algebraMap A A'' x) := fun x => (hφ x).trans (hjA (f x)).symm
  have hsurj : ∀ y : A'', ∃ (n : ℕ) (c : A'), j y = algebraMap A' _ c * ((algebraMap A' (FractionRing A') a)⁻¹) ^ n := by
    intro y
    refine (IsLocalization.Away.surj a y).elim fun n hn => hn.elim fun c hc => ⟨n, c, ?_⟩
    have h1 := congrArg j hc
    rw [map_mul, map_pow, hjA, hjA] at h1
    rw [← h1, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu.ne_zero), mul_one]
  have hji : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    refine (IsLocalization.Away.surj a y).elim fun n hn => hn.elim fun c hc => ?_
    have h1 := congrArg j hc
    rw [map_mul, hy, zero_mul, hjA] at h1
    have hc0 : c = 0 := (map_eq_zero_iff _ (IsFractionRing.injective A' _)).mp h1.symm
    rw [hc0, map_zero] at hc
    exact (IsUnit.mul_left_eq_zero (IsUnit.pow n (IsLocalization.Away.algebraMap_isUnit a))).mp hc
  have hinv : j (IsLocalization.Away.invSelf a) = (algebraMap A' (FractionRing A') a)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hjA, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  let B : Set (FractionRing A') := Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}
  have hB : ∀ b ∈ B, AddMonoidAlgebra.single 0 b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R :=
    fun b hb => Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hB1 : ∀ b ∈ B, ∃ y : A'', j y = b := by
    intro b hb
    refine hb.elim (fun h => h.elim fun y hy => ⟨algebraMap A' A'' y, (hjA y).trans hy⟩) (fun h => ?_)
    rw [Set.mem_singleton_iff.mp h]
    exact ⟨_, hinv⟩
  have hB2 : ∀ y : A'', AddMonoidAlgebra.single 0 (j y) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := by
    intro y
    refine (hsurj y).elim fun n hn => hn.elim fun c hc => ?_
    rw [hc]
    show AddMonoidAlgebra.singleZeroRingHom (algebraMap A' _ c * ((algebraMap A' (FractionRing A') a)⁻¹) ^ n) ∈ _
    rw [map_mul, map_pow]
    exact mul_mem (hB _ (Or.inl ⟨c, rfl⟩)) (pow_mem (hB _ (Or.inr rfl)) n)
  have hk' : ∀ c : k, ∃ y : A'', algebraMap k (FractionRing A') c = j y :=
    fun c => (hk c).elim fun y hy => ⟨algebraMap A' A'' y, hy.trans (hjA y).symm⟩
  exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coordinateIdeal_baseChange_le_span_map φ j hj r hji B R hB1 hB2 hk' hR D cπ nπ

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.coordinateIdeal_baseChange_le_span_map : _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.LaurentChartBaseChangeDivisorIdeal.{u} := by
  intro k _ s W Y _ _ _ _ b φ hφ a ha r R hR D cπ nπ
  have := b.smooth
  have hf : (b.morphism.appTop.hom).Smooth := HasRingHomProperty.appTop (P := @AlgebraicGeometry.Smooth) b.morphism inferInstance
  have hk : ∀ c : k, ∃ y : Γ(Y.variety.X, ⊤), algebraMap k (FractionRing Γ(Y.variety.X, ⊤)) c =
      algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) y := fun c => ⟨_, rfl⟩
  exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coordinateIdeal_baseChange_le_of_smooth (A := Γ(W.variety.X, ⊤)) (A' := Γ(Y.variety.X, ⊤)) hk b.morphism.appTop.hom hf φ hφ a ha r R hR D cπ nπ

end

end Desingularization.FunctorialResolution.LaurentIntegralClosure.CoordinateIdealBaseChange
