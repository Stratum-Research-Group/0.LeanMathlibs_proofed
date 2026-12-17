import Foliation.AllRanks.Local.Slicing.DerivationAndFlowOnCompletion
import Foliation.AllRanks.Local.Slicing.SliceEquation

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

section Lie

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_lie_smul_left (a : E) (θ θ' : Derivation k E E) :
    ⁅a • θ, θ'⁆ = a • ⁅θ, θ'⁆ - (θ' a) • θ := by
  ext f
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.coe_sub,
    Pi.sub_apply, Derivation.leibniz]
  ring

theorem lie_mem_extendedFoliation {K : IntermediateField k E} {F : Submodule K (Derivation k K K)}
    (hF : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) {θ θ' : Derivation k E E} (hθ : θ ∈ extendedFoliation K F) (hθ' : θ' ∈ extendedFoliation K F) :
    ⁅θ, θ'⁆ ∈ extendedFoliation K F := by
  set S : Set (Derivation k E E) := {θ | ∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)} with hSdef
  have hFE : extendedFoliation K F = Submodule.span E S := rfl
  have gen : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S := by
    rintro x ⟨X, hX, hx⟩ y ⟨Y, hY, hy⟩
    refine ⟨⁅X, Y⁆, hF X hX Y hY, fun a => ?_⟩
    rw [Derivation.commutator_apply, Derivation.commutator_apply, hy, hx, hx, hy]
    simp
  have step1 : ∀ y ∈ S, ∀ x ∈ Submodule.span E S, ⁅x, y⁆ ∈ Submodule.span E S := by
    intro y hy x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (gen x hx y hy)
    | zero => simp
    | add x x' _ _ h h' => rw [add_lie]; exact Submodule.add_mem _ h h'
    | smul a x hx h =>
      rw [derivation_lie_smul_left]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hx)
  rw [hFE] at hθ hθ' ⊢
  induction hθ' using Submodule.span_induction with
  | mem y hy => exact step1 y hy θ hθ
  | zero => simp
  | add y y' _ _ h h' => rw [lie_add]; exact Submodule.add_mem _ h h'
  | smul b y hy h =>
    rw [← lie_skew, derivation_lie_smul_left, ← lie_skew y θ]
    have e : -(b • -⁅θ, y⁆ - θ b • y) = b • ⁅θ, y⁆ + θ b • y := by
      rw [smul_neg]; abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hy)

variable {S : Subalgebra k E} {ι : Type*} {x : ι → E}

theorem isLogDerivation_lie {θ θ' : Derivation k E E} (h : IsLogDerivation S x θ) (h' : IsLogDerivation S x θ') : IsLogDerivation S x ⁅θ, θ'⁆ := by
  refine ⟨fun s hs => ?_, fun i => ?_⟩
  · rw [Derivation.commutator_apply]; exact S.sub_mem (h.1 _ (h'.1 s hs)) (h'.1 _ (h.1 s hs))
  · obtain ⟨w, hw, hw1⟩ := h.2 i
    obtain ⟨w', hw', hw1'⟩ := h'.2 i
    refine ⟨θ w' - θ' w, S.sub_mem (h.1 _ hw') (h'.1 _ hw), ?_⟩
    rw [Derivation.commutator_apply, hw1', hw1, Derivation.leibniz, Derivation.leibniz, hw1, hw1']
    simp only [smul_eq_mul]; ring

theorem isLogDerivation_sub {θ θ' : Derivation k E E} (h : IsLogDerivation S x θ) (h' : IsLogDerivation S x θ') : IsLogDerivation S x (θ - θ') := by
  refine ⟨fun s hs => ?_, fun i => ?_⟩
  · simp only [Derivation.coe_sub, Pi.sub_apply]; exact S.sub_mem (h.1 s hs) (h'.1 s hs)
  · obtain ⟨w, hw, hw1⟩ := h.2 i
    obtain ⟨w', hw', hw1'⟩ := h'.2 i
    refine ⟨w - w', S.sub_mem hw hw', ?_⟩
    simp only [Derivation.coe_sub, Pi.sub_apply, hw1, hw1']; ring

theorem isLogDerivation_smul {θ : Derivation k E E} {a : E} (ha : a ∈ S) (h : IsLogDerivation S x θ) : IsLogDerivation S x (a • θ) := by
  refine ⟨fun s hs => ?_, fun i => ?_⟩
  · simp only [Derivation.smul_apply, smul_eq_mul]; exact S.mul_mem ha (h.1 s hs)
  · obtain ⟨w, hw, hw1⟩ := h.2 i
    refine ⟨a * w, S.mul_mem ha hw, ?_⟩
    simp only [Derivation.smul_apply, smul_eq_mul, hw1]; ring

end Lie

section Mon

variable {E : Type*} [Field E]

theorem laurentMonomial_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → E) (b : ι) :
    laurentMonomial z (Pi.single b (1 : ℤ)) = z b := by
  unfold laurentMonomial
  rw [Finset.prod_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · simp

end Mon

section ChartVar

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} (C : RationalChart D)

def boundaryVarIndex : Fin C.r ⊕ Fin D.numBoundary → Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c
  | .inl i => .inl i
  | .inr i => .inr (.inl i)

theorem vars_boundaryVarIndex (b : Fin C.r ⊕ Fin D.numBoundary) : C.vars (boundaryVarIndex C b) = C.boundary b := by
  cases b <;> rfl

theorem bdy_not_dvd_u (hH : IsHenselizationAtOrigin C.κ C.R C.vars) (b : Fin C.r ⊕ Fin D.numBoundary) (p : Fin C.c) (w : C.R) :
    C.boundary b ≠ C.u p * w := by
  classical
  obtain ⟨-, hHL, hy, hspan, hUP⟩ := hH
  let _ : HenselianLocalRing (PowerSeries C.κ) := mvPowerSeries_henselian Unit C.κ
  let bv : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c → PowerSeries C.κ :=
    fun v => if v = boundaryVarIndex C b then PowerSeries.X else 0
  have hX : PowerSeries.X ∈ maximalIdeal (PowerSeries C.κ) := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨v, hv⟩
    have := congrArg (PowerSeries.coeff 0) v.mul_inv
    rw [hv, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_one] at this
    exact zero_ne_one this
  have hb : ∀ v, bv v ∈ maximalIdeal (PowerSeries C.κ) := fun v => by
    simp only [bv]; split_ifs
    · exact hX
    · exact Ideal.zero_mem _
  obtain ⟨ψ, ⟨-, hψv⟩, -⟩ := hUP (PowerSeries C.κ) bv hb
  intro h
  have h1 : ψ (C.boundary b) = PowerSeries.X := by
    rw [← vars_boundaryVarIndex, hψv]; simp [bv]
  have h2 : ψ (C.u p) = 0 := by
    show ψ (C.vars (.inr (.inr p))) = 0
    rw [hψv]; simp only [bv]
    rw [if_neg]; cases b <;> simp [boundaryVarIndex]
  have := congrArg ψ h
  rw [h1, map_mul, h2, zero_mul] at this
  exact PowerSeries.X_ne_zero this

end ChartVar

section PreFacts

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D)

theorem v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one {n ρ : ℕ} (hP : P.IsAdmissible n ρ) :
    P.normalizedDerivation ∈ extendedFoliation D.K D.F ∧ IsLogDerivation P.chart.R (chartBoundary P.chart) P.normalizedDerivation ∧ P.normalizedDerivation P.sliceElement = 1 ∧
      (∀ c z, IsHomogeneousForSecondGrading P.chart P.boundaryScale c z → IsHomogeneousForSecondGrading P.chart P.boundaryScale (c - P.sliceExponent) (P.normalizedDerivation z)) ∧
      ∀ z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, P.normalizedDerivation z ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by
  obtain ⟨hS, hP1, h1, h1R, hComp, hSl⟩ := hP
  have h5 := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale h1 h1R hComp P.sliceCoefficient P.sliceExponent hSl
  dsimp only at h5
  obtain ⟨⟨-, hVFE, hVlam, hVu⟩, ⟨-, -, -, -, -, hVhom, hVosh⟩, -⟩ := h5
  exact ⟨hVFE, hVlam, hVu, hVhom, hVosh⟩

theorem ut_mem_scaledBoundaryNormalization {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : P.sliceElement ∈ scaledBoundaryNormalization P.chart P.boundaryScale := hP.2.2.2.2.2.2.2.2.1

theorem scaledBoundaryNormalization_le_R {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {z : E} (hz : z ∈ scaledBoundaryNormalization P.chart P.boundaryScale) : z ∈ P.chart.R :=
  ((hP.2.2.2.1.2.2.2.1 z).2 hz).1

theorem v_mem_foliationLogDerivations {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : P.normalizedDerivation ∈ P.foliationLogDerivations := by
  obtain ⟨hVFE, hVlam, -, hVhom, hVosh⟩ := v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP
  obtain ⟨hS, hP1, h1, h1R, hComp, hSl⟩ := hP
  refine ⟨hVFE, hVosh, fun b => ?_⟩
  classical
  have hA := hS.isOfRationalType.2.1
  have hn := boundary_ne_zero_of_satisfiesConditionsWithoutDensity k Ω hS.satisfiesConditionsWithoutDensity
  have hepU := isUnitIn_ep P.chart hA h1 h1R.1 b
  have hep : ∀ b, P.boundaryScale b ≠ 0 := fun b => (isUnitIn_ep P.chart hA h1 h1R.1 b).2.1
  have hz := zs_ne_zero P.chart hA hn hep
  obtain ⟨w, hw, hwe⟩ := hVlam.2 b
  set q := w + P.normalizedDerivation (P.boundaryScale b) * (P.boundaryScale b)⁻¹ with hq
  have hzs : scaledBoundary P.chart P.boundaryScale b = P.boundaryScale b * chartBoundary P.chart b := rfl
  have hVz : P.normalizedDerivation (scaledBoundary P.chart P.boundaryScale b) = scaledBoundary P.chart P.boundaryScale b * q := by
    rw [hzs, Derivation.leibniz, hwe, hq]
    simp only [smul_eq_mul]
    field_simp [hepU.2.1]
  have hqR : q ∈ P.chart.R := P.chart.R.add_mem hw (P.chart.R.mul_mem (hVlam.1 _ (h1R.1 b)) hepU.2.2)
  have hqK : q ∈ scaledBoundaryField P.chart P.boundaryScale := by
    obtain ⟨k₀, hk₀, hk⟩ := hVhom (Pi.single b 1) (scaledBoundary P.chart P.boundaryScale b) ⟨1, D.K.one_mem, by rw [laurentMonomial_single_one, one_mul]⟩
    have : q = k₀ * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Pi.single b 1 - P.sliceExponent) / scaledBoundary P.chart P.boundaryScale b := by
      rw [← hk, hVz]; field_simp [hz b]
    rw [this]
    exact div_mem (mul_mem (mem_scaledBoundaryField_of_mem_K P.chart P.boundaryScale hk₀) (laurentMonomial_mem_scaledBoundaryField P.chart P.boundaryScale _)) (zs_mem_scaledBoundaryField P.chart P.boundaryScale b)
  exact ⟨q, (h1R.2.2.2.1 q).1 ⟨hqR, hqK⟩, hVz⟩

theorem sub_apply_ut_smul_V_mem_sliceTangentDerivations {n ρ : ℕ} (hP : P.IsAdmissible n ρ) :
    ∀ θ ∈ P.foliationLogDerivations, θ P.sliceElement ∈ scaledBoundaryNormalization P.chart P.boundaryScale ∧ θ - θ P.sliceElement • P.normalizedDerivation ∈ P.sliceTangentDerivations := by
  intro θ hθ
  have hV := v_mem_foliationLogDerivations P hP
  have hVu := (v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP).2.2.1
  have hu : θ P.sliceElement ∈ scaledBoundaryNormalization P.chart P.boundaryScale := hθ.2.1 _ (ut_mem_scaledBoundaryNormalization P hP)
  refine ⟨hu, ⟨Submodule.sub_mem _ hθ.1 (Submodule.smul_mem _ _ hV.1), isLogDerivation_sub hθ.2 (isLogDerivation_smul hu hV.2)⟩, ?_⟩
  simp only [Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul, hVu, mul_one, sub_self]

theorem lie_mem_sliceTangentDerivations {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : ∀ θ ∈ P.sliceTangentDerivations, ∀ θ' ∈ P.sliceTangentDerivations, ⁅θ, θ'⁆ ∈ P.sliceTangentDerivations := by
  intro θ hθ θ' hθ'
  refine ⟨⟨lie_mem_extendedFoliation hP.1.satisfiesConditionsWithoutDensity.F_lie_closed hθ.1.1 hθ'.1.1, isLogDerivation_lie hθ.1.2 hθ'.1.2⟩, ?_⟩
  rw [Derivation.commutator_apply, hθ.2, hθ'.2, map_zero, map_zero, sub_zero]

theorem lie_V_mem_sliceTangentDerivations {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : ∀ θ ∈ P.sliceTangentDerivations, ⁅P.normalizedDerivation, θ⁆ ∈ P.sliceTangentDerivations := by
  intro θ hθ
  have hV := v_mem_foliationLogDerivations P hP
  have hVu := (v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP).2.2.1
  refine ⟨⟨lie_mem_extendedFoliation hP.1.satisfiesConditionsWithoutDensity.F_lie_closed hV.1 hθ.1.1, isLogDerivation_lie hV.2 hθ.1.2⟩, ?_⟩
  rw [Derivation.commutator_apply, hθ.2, hVu, map_zero, Derivation.map_one_eq_zero, sub_zero]

end PreFacts

section SliceH

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem sliceMapExtendByZero_coe (z : P.chart.R) : P.sliceMapExtendByZero jH (z : E) = jH z := by
  unfold SliceChoices.sliceMapExtendByZero; rw [dif_pos z.2]

theorem sliceMapExtendByZero_apply_of_mem_R {z : E} (hz : z ∈ P.chart.R) : P.sliceMapExtendByZero jH z = jH ⟨z, hz⟩ := by
  unfold SliceChoices.sliceMapExtendByZero; rw [dif_pos hz]

theorem sliceMapExtendByZero_mul {a b : E} (ha : a ∈ P.chart.R) (hb : b ∈ P.chart.R) : P.sliceMapExtendByZero jH (a * b) = P.sliceMapExtendByZero jH a * P.sliceMapExtendByZero jH b := by
  rw [sliceMapExtendByZero_apply_of_mem_R P jH ha, sliceMapExtendByZero_apply_of_mem_R P jH hb, sliceMapExtendByZero_apply_of_mem_R P jH (P.chart.R.mul_mem ha hb), ← map_mul]; rfl

theorem sliceMapExtendByZero_add {a b : E} (ha : a ∈ P.chart.R) (hb : b ∈ P.chart.R) : P.sliceMapExtendByZero jH (a + b) = P.sliceMapExtendByZero jH a + P.sliceMapExtendByZero jH b := by
  rw [sliceMapExtendByZero_apply_of_mem_R P jH ha, sliceMapExtendByZero_apply_of_mem_R P jH hb, sliceMapExtendByZero_apply_of_mem_R P jH (P.chart.R.add_mem ha hb), ← map_add]; rfl

theorem sliceMapExtendByZero_sum {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ P.chart.R) :
    P.sliceMapExtendByZero jH (∑ i ∈ s, f i) = ∑ i ∈ s, P.sliceMapExtendByZero jH (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, sliceMapExtendByZero_apply_of_mem_R P jH P.chart.R.zero_mem]
    exact map_zero jH
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ∈ P.chart.R := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, sliceMapExtendByZero_add P jH (hf i (Finset.mem_insert_self i s))
      (sum_mem hs), ih hs]

theorem sliceMapExtendByZero_prod {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ P.chart.R) :
    P.sliceMapExtendByZero jH (∏ i ∈ s, f i) = ∏ i ∈ s, P.sliceMapExtendByZero jH (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, sliceMapExtendByZero_apply_of_mem_R P jH P.chart.R.one_mem]
    exact map_one jH
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ∈ P.chart.R := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, sliceMapExtendByZero_mul P jH (hf i (Finset.mem_insert_self i s))
      (prod_mem hs), ih hs]

theorem sliceMapExtendByZero_pow {a : E} (ha : a ∈ P.chart.R) (m : ℕ) : P.sliceMapExtendByZero jH (a ^ m) = P.sliceMapExtendByZero jH a ^ m := by
  rw [sliceMapExtendByZero_apply_of_mem_R P jH ha, sliceMapExtendByZero_apply_of_mem_R P jH (pow_mem ha m), ← map_pow]; rfl

theorem zs_mem_R {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (b : Fin P.chart.r ⊕ Fin D.numBoundary) : scaledBoundary P.chart P.boundaryScale b ∈ P.chart.R :=
  P.chart.R.mul_mem (hP.2.2.2.1.1 b) (P.chart.boundary b).2

theorem zs_mem_scaledBoundaryNormalization {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (b : Fin P.chart.r ⊕ Fin D.numBoundary) : scaledBoundary P.chart P.boundaryScale b ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by
  obtain ⟨-, fb, hfb, -⟩ := hP.2.2.1.2.2.2.2.2.2.2.1
  rw [← hfb b]; exact (fb b).2

theorem laurentMonomial_zs_mem_scaledBoundaryNormalization_of_nonneg {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (e : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) (he : ∀ b, 0 ≤ e b) :
    laurentMonomial (scaledBoundary P.chart P.boundaryScale) e ∈ scaledBoundaryNormalization P.chart P.boundaryScale ∧ laurentMonomial (scaledBoundary P.chart P.boundaryScale) e ∈ P.chart.R ∧
      P.sliceMapExtendByZero jH (laurentMonomial (scaledBoundary P.chart P.boundaryScale) e) = laurentMonomial (P.sliceScaledBoundary jH) e := by
  have hm : ∀ z : Fin P.chart.r ⊕ Fin D.numBoundary → E, laurentMonomial z e = ∏ b, z b ^ (e b).toNat := fun z => by
    unfold laurentMonomial
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (he b)]
  have hmH : laurentMonomial (P.sliceScaledBoundary jH) e = ∏ b, P.sliceScaledBoundary jH b ^ (e b).toNat := by
    unfold laurentMonomial
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (he b)]
  rw [hm, hmH]
  refine ⟨prod_mem fun b _ => pow_mem (zs_mem_scaledBoundaryNormalization P hP b) _,
    prod_mem fun b _ => pow_mem (zs_mem_R P hP b) _, ?_⟩
  rw [sliceMapExtendByZero_prod P jH _ _ fun b _ => pow_mem (zs_mem_R P hP b) _]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [sliceMapExtendByZero_pow P jH (zs_mem_R P hP b)]; rfl

theorem ut_mem_R {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : P.sliceElement ∈ P.chart.R := scaledBoundaryNormalization_le_R P hP (ut_mem_scaledBoundaryNormalization P hP)

theorem ut_mem_maximalIdeal {n ρ : ℕ} (hP : P.IsAdmissible n ρ) [IsLocalRing P.chart.R] :
    (⟨P.sliceElement, ut_mem_R P hP⟩ : P.chart.R) ∈ maximalIdeal P.chart.R := by
  obtain ⟨w0, hw0, hut⟩ := hP.2.2.2.2.2.2.2.1
  obtain ⟨-, hHL, hy, -⟩ := hP.1.isOfRationalType.1.isHenselizationAtOrigin
  have e : (⟨P.sliceElement, ut_mem_R P hP⟩ : P.chart.R) = ⟨w0, hw0.1⟩ * P.chart.u P.sliceCoordinate := Subtype.ext hut
  rw [e]; exact Ideal.mul_mem_left _ _ (hy (.inr (.inr P.sliceCoordinate)))

theorem sliceMapExtendByZero_eq_zero_iff_ut_dvd (hj : P.IsSliceMap jH) {z : E} (hz : z ∈ P.chart.R) :
    P.sliceMapExtendByZero jH z = 0 ↔ ∃ w ∈ P.chart.R, z = P.sliceElement * w := by
  rw [sliceMapExtendByZero_apply_of_mem_R P jH hz]; exact hj.2.1 ⟨z, hz⟩

theorem zb_ne_zero {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) (b : Fin P.chart.r ⊕ Fin D.numBoundary) :
    P.sliceScaledBoundary jH b ≠ 0 := by
  intro h0
  obtain ⟨w, hwR, hw⟩ := (sliceMapExtendByZero_eq_zero_iff_ut_dvd P jH hj (zs_mem_R P hP b)).1 h0
  obtain ⟨hS, -, h1, h1R, -, hSl⟩ := hP
  obtain ⟨w0, hw0, hut⟩ := hSl.2.2.1
  have hepU := isUnitIn_ep P.chart hS.isOfRationalType.2.1 h1 h1R.1 b
  apply bdy_not_dvd_u P.chart hS.isOfRationalType.1.isHenselizationAtOrigin b P.sliceCoordinate ⟨w0 * w * (P.boundaryScale b)⁻¹, P.chart.R.mul_mem (P.chart.R.mul_mem hw0.1 hwR) hepU.2.2⟩
  apply Subtype.ext
  show ((P.chart.boundary b : P.chart.R) : E) = ((P.chart.u P.sliceCoordinate : P.chart.R) : E) * (w0 * w * (P.boundaryScale b)⁻¹)
  have hzs : scaledBoundary P.chart P.boundaryScale b = P.boundaryScale b * ((P.chart.boundary b : P.chart.R) : E) := rfl
  have hut' : P.sliceElement = w0 * ((P.chart.u P.sliceCoordinate : P.chart.R) : E) := hut
  have e1 : ((P.chart.boundary b : P.chart.R) : E) = scaledBoundary P.chart P.boundaryScale b * (P.boundaryScale b)⁻¹ := by
    rw [hzs, mul_comm (P.boundaryScale b), mul_assoc, mul_inv_cancel₀ hepU.2.1, mul_one]
  rw [e1, hw, hut']; ring

theorem laurentMonomial_zb_ne_zero {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) (c : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) :
    laurentMonomial (P.sliceScaledBoundary jH) c ≠ 0 :=
  laurentMonomial_ne_zero (zb_ne_zero P jH hP hj) c

theorem mem_chartIntersectBase_iff_mem_R_and_mem_K {z : E} : z ∈ chartIntersectBase P.chart ↔ z ∈ P.chart.R ∧ z ∈ D.K := Iff.rfl

theorem mem_scaledBoundaryNormalization_of_mem_chartIntersectBase {z : E} (hz : z ∈ chartIntersectBase P.chart) : z ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by
  refine ⟨?_, mem_scaledBoundaryField_of_mem_K P.chart P.boundaryScale hz.2⟩
  show IsIntegral (chartIntersectBase P.chart) z
  exact isIntegral_algebraMap (x := (⟨z, hz⟩ : chartIntersectBase P.chart))

theorem mem_sliceBaseRing_iff {x : EH} : x ∈ P.sliceBaseRing jH ↔ ∃ a : P.chart.R, (a : E) ∈ chartIntersectBase P.chart ∧ jH a = x := by
  unfold SliceChoices.sliceBaseRing
  rw [Subalgebra.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩

theorem mem_sliceScaledNormalization_iff {x : EH} : x ∈ P.sliceScaledNormalization jH ↔ ∃ a : P.chart.R, (a : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale ∧ jH a = x := by
  unfold SliceChoices.sliceScaledNormalization
  rw [Subalgebra.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩

theorem mem_sliceScaledNormalization_and_sliceField_of_mem_sliceBaseRing {x : EH} (hx : x ∈ P.sliceBaseRing jH) : x ∈ P.sliceScaledNormalization jH ∧ x ∈ P.sliceField jH := by
  refine ⟨?_, IntermediateField.subset_adjoin k _ hx⟩
  obtain ⟨a, ha, rfl⟩ := (mem_sliceBaseRing_iff P jH).1 hx
  exact (mem_sliceScaledNormalization_iff P jH).2 ⟨a, mem_scaledBoundaryNormalization_of_mem_chartIntersectBase P ha, rfl⟩

theorem isUnit_mul_of_sliceMap_mul_eq_one {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) [IsLocalRing P.chart.R] (a c : P.chart.R)
    (h : jH a * jH c = 1) : IsUnit (a * c) := by
  have h0 : jH (a * c - 1) = 0 := by rw [map_sub, map_mul, h, map_one, sub_self]
  obtain ⟨w, hwR, hw⟩ := (hj.2.1 _).1 h0
  have e : a * c - 1 = ⟨P.sliceElement, ut_mem_R P hP⟩ * ⟨w, hwR⟩ := Subtype.ext hw
  by_contra hnu
  have hm : a * c ∈ maximalIdeal P.chart.R := (mem_maximalIdeal _).2 hnu
  have hm' : (⟨P.sliceElement, ut_mem_R P hP⟩ : P.chart.R) * ⟨w, hwR⟩ ∈ maximalIdeal P.chart.R :=
    Ideal.mul_mem_right _ _ (ut_mem_maximalIdeal P hP)
  have : (1 : P.chart.R) ∈ maximalIdeal P.chart.R := by
    have := Ideal.sub_mem _ hm hm'
    rwa [← e, sub_sub_cancel] at this
  exact (maximalIdeal.isMaximal P.chart.R).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem isLocalRing_sliceBaseRing {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) : IsLocalRing (P.sliceBaseRing jH) := by
  obtain ⟨-, hHL, -⟩ := hP.1.isOfRationalType.1.isHenselizationAtOrigin
  have : IsLocalRing P.chart.R := hHL.toIsLocalRing
  refine IsLocalRing.of_nonunits_add ?_
  intro x y hx hy hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨a, ha, hxa⟩ := (mem_sliceBaseRing_iff P jH).1 x.2
  obtain ⟨b, hb, hyb⟩ := (mem_sliceBaseRing_iff P jH).1 y.2
  obtain ⟨c, hc, hvc⟩ := (mem_sliceBaseRing_iff P jH).1 v.2
  have h1 : jH (a + b) * jH c = 1 := by
    rw [map_add, hxa, hyb, hvc]
    have := congrArg Subtype.val hv
    simpa using this
  have hu' : IsUnit (a + b) := isUnit_of_mul_isUnit_left (isUnit_mul_of_sliceMap_mul_eq_one P jH hP hj _ _ h1)
  have key : ∀ (z : P.sliceBaseRing jH) (a : P.chart.R), (a : E) ∈ chartIntersectBase P.chart → jH a = z → IsUnit a → IsUnit z := by
    intro z a ha hza hau
    obtain ⟨a', ha'⟩ := hau.exists_right_inv
    have ha'E : (a' : E) = (a : E)⁻¹ := by
      have := congrArg Subtype.val ha'
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
      exact eq_inv_of_mul_eq_one_right this
    have ha'O : (a' : E) ∈ chartIntersectBase P.chart := ⟨a'.2, by rw [ha'E]; exact D.K.inv_mem ha.2⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨jH a', (mem_sliceBaseRing_iff P jH).2 ⟨a', ha'O, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    show (z : EH) * jH a' = 1
    rw [← hza, ← map_mul, ha', map_one]
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu' with h | h
  · exact hx (key x a ha hxa h)
  · exact hy (key y b hb hyb h)

theorem sliceMapExtendByZero_mem_sliceField_of_mem_chartIntersectBase {z : E} (hz : z ∈ chartIntersectBase P.chart) : P.sliceMapExtendByZero jH z ∈ P.sliceField jH :=
  IntermediateField.subset_adjoin k _ ((mem_sliceBaseRing_iff P jH).2 ⟨⟨z, hz.1⟩, hz, (sliceMapExtendByZero_apply_of_mem_R P jH hz.1).symm⟩)

theorem sliceMapExtendByZero_mul_laurentMonomial_inv_mem_sliceField {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) (c : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) {t : E}
    (ht : t ∈ scaledBoundaryNormalization P.chart P.boundaryScale) (htK : IsHomogeneousForSecondGrading P.chart P.boundaryScale c t) :
    P.sliceMapExtendByZero jH t * (laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹ ∈ P.sliceField jH := by
  obtain ⟨f, hf, rfl⟩ := htK
  have hzb := zb_ne_zero P jH hP hj
  have hzs : ∀ b, scaledBoundary P.chart P.boundaryScale b ≠ 0 := fun b h0 => hzb b (by
    show P.sliceMapExtendByZero jH (scaledBoundary P.chart P.boundaryScale b) = 0
    rw [h0, sliceMapExtendByZero_apply_of_mem_R P jH P.chart.R.zero_mem]; exact map_zero jH)
  set cp : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ := fun b => ((c b).toNat : ℤ) with hcp
  set cm : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ := fun b => ((-c b).toNat : ℤ) with hcm
  have hN1 : (1 : ℤ) ≤ P.gradingExponent := by exact_mod_cast hP.2.2.1.1
  set e2 : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ := (P.gradingExponent : ℤ) • cp with he2
  set e1 : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ := cm + ((P.gradingExponent : ℤ) - 1) • cp with he1
  have hce : c + e1 = e2 := by
    funext b
    simp only [he1, he2, hcp, hcm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := Int.toNat_sub_toNat_neg (c b)
    linear_combination (-1 : ℤ) * this
  have he1n : ∀ b, 0 ≤ e1 b := fun b => by
    simp only [he1, hcp, hcm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (Int.natCast_nonneg _) (mul_nonneg (by linarith) (Int.natCast_nonneg _))
  have he2n : ∀ b, 0 ≤ e2 b := fun b => by
    simp only [he2, hcp, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (by linarith) (Int.natCast_nonneg _)
  clear_value e1 e2
  obtain ⟨h1O, h1R, h1j⟩ := laurentMonomial_zs_mem_scaledBoundaryNormalization_of_nonneg P jH hP e1 he1n
  obtain ⟨h2O, h2R, h2j⟩ := laurentMonomial_zs_mem_scaledBoundaryNormalization_of_nonneg P jH hP e2 he2n
  have h2K : laurentMonomial (scaledBoundary P.chart P.boundaryScale) e2 ∈ D.K := by
    refine (hP.2.2.1.2.2.2.2.1 e2).2 ?_
    rw [he2, natCast_zsmul]; exact hP.2.2.1.2.1 cp
  have htR : f * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ∈ P.chart.R := scaledBoundaryNormalization_le_R P hP ht
  have hh : f * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) e1 = f * laurentMonomial (scaledBoundary P.chart P.boundaryScale) e2 := by
    rw [mul_assoc, ← laurentMonomial_add hzs, hce]
  have hhO : f * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) e1 ∈ chartIntersectBase P.chart :=
    ⟨P.chart.R.mul_mem htR h1R, by rw [hh]; exact D.K.mul_mem hf h2K⟩
  have hA := sliceMapExtendByZero_mem_sliceField_of_mem_chartIntersectBase P jH hhO
  have hB := sliceMapExtendByZero_mem_sliceField_of_mem_chartIntersectBase P jH (show laurentMonomial (scaledBoundary P.chart P.boundaryScale) e2 ∈ chartIntersectBase P.chart from ⟨h2R, h2K⟩)
  rw [sliceMapExtendByZero_mul P jH htR h1R, h1j] at hA
  rw [h2j] at hB
  have e : P.sliceMapExtendByZero jH (f * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c) * (laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹ =
      P.sliceMapExtendByZero jH (f * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c) * laurentMonomial (P.sliceScaledBoundary jH) e1 * (laurentMonomial (P.sliceScaledBoundary jH) e2)⁻¹ := by
    rw [← hce, laurentMonomial_add hzb]
    have h1 := laurentMonomial_ne_zero hzb e1
    have h2 := laurentMonomial_ne_zero hzb c
    field_simp
  rw [e]
  exact mul_mem hA (inv_mem hB)

theorem sliceScaledNormalization_eq_sum_sliceField_mul_laurentMonomial {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) :
    ∀ w ∈ P.sliceScaledNormalization jH, ∃ (s : Finset (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ)) (f : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → EH),
      (∀ c ∈ s, f c ∈ P.sliceField jH ∧ f c * laurentMonomial (P.sliceScaledBoundary jH) c ∈ P.sliceScaledNormalization jH) ∧ w = ∑ c ∈ s, f c * laurentMonomial (P.sliceScaledBoundary jH) c := by
  intro w hw
  obtain ⟨o, ho, rfl⟩ := (mem_sliceScaledNormalization_iff P jH).1 hw
  obtain ⟨s, f, hf, hof⟩ := hP.2.2.1.2.2.2.2.2.2.1 (o : E) ho
  have hz := laurentMonomial_zb_ne_zero P jH hP hj
  have hR : ∀ c ∈ s, f c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ∈ P.chart.R := fun c hc => scaledBoundaryNormalization_le_R P hP (hf c hc).2
  refine ⟨s, fun c => P.sliceMapExtendByZero jH (f c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c) * (laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹, fun c hc => ⟨?_, ?_⟩, ?_⟩
  · exact sliceMapExtendByZero_mul_laurentMonomial_inv_mem_sliceField P jH hP hj c (hf c hc).2 ⟨f c, (hf c hc).1, rfl⟩
  · rw [inv_mul_cancel_right₀ (hz c)]
    exact (mem_sliceScaledNormalization_iff P jH).2 ⟨⟨_, hR c hc⟩, (hf c hc).2, (sliceMapExtendByZero_apply_of_mem_R P jH (hR c hc)).symm⟩
  · simp_rw [inv_mul_cancel_right₀ (hz _)]
    rw [← sliceMapExtendByZero_coe, hof, sliceMapExtendByZero_sum P jH _ _ hR]

theorem sliceScaledNormalization_le_adjoin_zb {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) :
    ∀ w ∈ P.sliceScaledNormalization jH, w ∈ IntermediateField.adjoin (P.sliceField jH) (Set.range (P.sliceScaledBoundary jH)) := by
  intro w hw
  obtain ⟨s, f, hf, rfl⟩ := sliceScaledNormalization_eq_sum_sliceField_mul_laurentMonomial P jH hP hj w hw
  refine sum_mem fun c hc => mul_mem ?_ ?_
  · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (P.sliceField jH) (Set.range (P.sliceScaledBoundary jH)))
      ⟨f c, (hf c hc).1⟩
  · exact prod_mem fun b _ => zpow_mem (IntermediateField.subset_adjoin (P.sliceField jH) (Set.range (P.sliceScaledBoundary jH)) ⟨b, rfl⟩) _

end SliceH

end Foliation.AllRanks.Local.Slicing
