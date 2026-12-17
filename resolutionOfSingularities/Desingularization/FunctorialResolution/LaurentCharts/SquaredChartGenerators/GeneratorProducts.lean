import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.NodeInvariantFacts
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
namespace Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.GeneratorProducts
universe u

section

open AddMonoidAlgebra

section

variable {K : Type u} [Field K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff (τ : Fin r → K) (c : K) (w : Fin r → ℤ) : K := c ^ 2 * ∏ D : Fin r, τ D ^ (-(w D))

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → K) : Fin m → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := fun a => single (w a) (c a)

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → K) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  Set.image2 (· * ·) (Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c)) (Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c))

end

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

section

variable {K : Type u} [Field K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.torusPower (τ : Fin r → K) (D : Fin r) (n : ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single (n • (2 • Pi.single D (1 : ℤ))) (τ D ^ n)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.torusPower_mem {k : Type u} [Field k] [Algebra k K] (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (τ : Fin r → K)
    (hτS : ∀ D, single (2 • Pi.single D 1) (τ D) ∈ S ∧ single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ S)
    (D : Fin r) (n : ℤ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.torusPower τ D n ∈ S := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have h := S.pow_mem (hτS D).1 m
    rw [single_pow] at h
    unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.torusPower
    rwa [natCast_zsmul, zpow_natCast]
  · have h := S.pow_mem (hτS D).2 m
    rw [single_pow] at h
    unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.torusPower
    rwa [neg_smul, natCast_zsmul, zpow_neg, zpow_natCast, ← inv_pow, ← smul_neg]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.single_zero_sq_mul_prod_eq (τ : Fin r → K) (w : Fin r → ℤ) (c : K) :
    (single 0 (c ^ 2 * ∏ D : Fin r, τ D ^ (-(w D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
      single w c * single w c * ∏ D : Fin r, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.torusPower τ D (-(w D)) := by
  classical
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.torusPower
  rw [AddMonoidAlgebra.prod_single, single_mul_single, single_mul_single]
  congr 1
  · ext D'
    simp [Finset.sum_apply, Pi.single_apply]
    ring
  · ring

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.single_zero_injective {y z : K} (h : (single 0 y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 z) : y = z := by
  rcases AddMonoidAlgebra.single_inj.mp h with ⟨-, h⟩ | ⟨h1, h2⟩
  · exact h
  · rw [h1, h2]

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.exists_degreeZero_generator_list (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra S) (hN : IsNoetherianRing S)
    (C3 : Subalgebra A (FractionRing A))
    (hC3 : (fun x => single 0 x) '' (C3 : Set (FractionRing A)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)))
    (τ : Fin r → FractionRing A) (hτ : ∀ D, τ D ≠ 0)
    (hτS : ∀ D, single (2 • Pi.single D 1) (τ D) ∈ S ∧ single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ S)
    {m : ℕ} (w : Fin m → Fin r → ℤ) (c : Fin m → FractionRing A) (hc : ∀ a, c a ≠ 0)
    (hxS : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c a ∈ S) :
    ∃ L : List (FractionRing A), (∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff τ (c a) (w a) ∈ L) ∧ (∀ z ∈ L, z ∈ C3 ∧ z ≠ 0) ∧
      (Submodule.span C3 {z | z ∈ L} : Set (FractionRing A)) =
        {z | single 0 z ∈ Submodule.span S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c)} := by
  classical
  set M : Submodule S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) := Submodule.span S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) with hM
  have hC3S : ∀ y ∈ C3, (single 0 y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ S := fun y hy => by
    have h : (single 0 y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := hC3 ▸ ⟨y, hy, rfl⟩
    exact (Algebra.mem_inf.mp h).1
  have hmemC3 : ∀ z : FractionRing A, (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ S → z ∈ C3 := fun z hz => by
    have h : (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) :=
      Algebra.mem_inf.mpr ⟨hz, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
    rw [← hC3] at h
    obtain ⟨y, hy, hyz⟩ := h
    rwa [← _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.single_zero_injective hyz]
  have hxxS : _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c ⊆ S := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact S.mul_mem (hxS a) (hxS b)
  have hMS : ∀ x ∈ M, x ∈ S := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hxxS hx
    | zero => exact S.zero_mem
    | add x y _ _ hx hy => exact S.add_mem hx hy
    | smul s x _ hx => rw [Subalgebra.smul_def]; exact S.mul_mem s.2 hx
  have hsmul : ∀ y ∈ C3, ∀ z : FractionRing A, (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ M →
      (single 0 (y * z) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ M := fun y hy z hz => by
    have e : (single 0 (y * z) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
        (⟨_, hC3S y hy⟩ : S) • (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) := by
      change _ = (single 0 y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * single 0 z
      rw [single_mul_single, add_zero]
    rw [e]
    exact M.smul_mem _ hz
  let N : Submodule C3 (FractionRing A) :=
    { carrier := {z | (single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ M}
      add_mem' := fun {a b} ha hb => by
        show (single 0 (a + b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ M
        rw [single_add]; exact M.add_mem ha hb
      zero_mem' := by show (single 0 0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ M; rw [single_zero]; exact M.zero_mem
      smul_mem' := fun y z hz => by
        show (single 0 (y • z) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ M
        rw [Subalgebra.smul_def]
        exact hsmul y y.2 z hz }
  let I0 : Ideal C3 := N.comap (Algebra.linearMap C3 (FractionRing A))
  have hNZ : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.isNoetherianRing_degreeZeroPart hS hN
  let φ : C3 →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S :=
    { toFun := fun y => ⟨single 0 (y : FractionRing A), Algebra.mem_inf.mpr ⟨hC3S y y.2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩⟩
      map_one' := Subtype.ext (by show (single 0 (1 : FractionRing A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = 1; rfl)
      map_mul' := fun y z => Subtype.ext (by
        show (single 0 ((y : FractionRing A) * z) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 (y : FractionRing A) * single 0 (z : FractionRing A)
        rw [single_mul_single, add_zero])
      map_zero' := Subtype.ext (by show (single 0 (0 : FractionRing A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = 0; rw [single_zero])
      map_add' := fun y z => Subtype.ext (by
        show (single 0 ((y : FractionRing A) + z) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 (y : FractionRing A) + single 0 (z : FractionRing A)
        rw [single_add]) }
  have hφ : Function.Bijective φ := by
    refine ⟨fun y z hyz => ?_, fun x => ?_⟩
    · have h : (single 0 (y : FractionRing A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 (z : FractionRing A) :=
        congrArg Subtype.val hyz
      exact Subtype.ext (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.single_zero_injective h)
    · have hx : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := x.2
      rw [← hC3] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  have : IsNoetherianRing C3 := isNoetherianRing_of_ringEquiv (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S) (RingEquiv.ofBijective φ hφ).symm
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian I0 : I0.FG)
  let sq : Fin m → FractionRing A := fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff τ (c a) (w a)
  have hsq0 : ∀ a, sq a ≠ 0 := fun a =>
    mul_ne_zero (pow_ne_zero _ (hc a)) (Finset.prod_ne_zero_iff.mpr fun D _ => zpow_ne_zero _ (hτ D))
  have hsqM : ∀ a, (single 0 (sq a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ M := fun a => by
    show (single 0 (c a ^ 2 * ∏ D : Fin r, τ D ^ (-(w a D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ M
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.single_zero_sq_mul_prod_eq, mul_comm]
    have hP : (∏ D : Fin r, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.torusPower τ D (-(w a D))) ∈ S := S.prod_mem fun D _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.torusPower_mem S τ hτS D _
    have e : (∏ D : Fin r, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.torusPower τ D (-(w a D))) * (single (w a) (c a) * single (w a) (c a)) =
        (⟨_, hP⟩ : S) • (single (w a) (c a) * single (w a) (c a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) := rfl
    rw [e]
    exact M.smul_mem _ (Submodule.subset_span ⟨_, ⟨a, rfl⟩, _, ⟨a, rfl⟩, rfl⟩)
  refine ⟨List.ofFn sq ++ (T.toList.map (fun t : C3 => (t : FractionRing A))).filter (fun z => decide (z ≠ 0)),
    fun a => List.mem_append_left _ (List.mem_ofFn.mpr ⟨a, rfl⟩), fun z hz => ?_, ?_⟩
  · rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hz
      exact ⟨hmemC3 _ (hMS _ (hsqM a)), hsq0 a⟩
    · obtain ⟨hz, hz0⟩ := List.mem_filter.mp hz
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hz
      exact ⟨t.2, of_decide_eq_true hz0⟩
  · ext z
    constructor
    · intro hz
      have hle : Submodule.span C3 {z | z ∈ List.ofFn sq ++ (T.toList.map (fun t : C3 => (t : FractionRing A))).filter
          (fun z => decide (z ≠ 0))} ≤ N := by
        refine Submodule.span_le.mpr fun z hz => ?_
        rcases List.mem_append.mp hz with hz | hz
        · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hz
          exact hsqM a
        · obtain ⟨hz, -⟩ := List.mem_filter.mp hz
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
          have htI : t ∈ I0 := hT ▸ Submodule.subset_span (Finset.mem_toList.mp ht)
          exact htI
      exact hle hz
    · intro hz
      have hzC : z ∈ C3 := hmemC3 z (hMS _ hz)
      have hzI : (⟨z, hzC⟩ : C3) ∈ I0 := hz
      rw [← hT] at hzI
      have key : ∀ y : C3, y ∈ Submodule.span C3 (T : Set C3) →
          (y : FractionRing A) ∈ Submodule.span C3 {z | z ∈ List.ofFn sq ++
            (T.toList.map (fun t : C3 => (t : FractionRing A))).filter (fun z => decide (z ≠ 0))} := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          by_cases h0 : (y : FractionRing A) = 0
          · rw [h0]; exact Submodule.zero_mem _
          · refine Submodule.subset_span (List.mem_append_right _ (List.mem_filter.mpr ⟨?_, decide_eq_true h0⟩))
            exact List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
        | smul a x _ hx =>
          have e : ((a • x : C3) : FractionRing A) = a • (x : FractionRing A) := rfl
          rw [e]
          exact Submodule.smul_mem _ a hx
      exact key _ hzI

end

end

end Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.GeneratorProducts
