import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.GaussTupleEvalNorms
import Desingularization.LogResolution.StableChartRefinement.PresentedFunction
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.NormLtOneIdeal
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.ValuationCharts.TrivialValuationDerivations
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace CompatibleAutomorphisms
open Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

variable {Z : GaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem norm_div_sub_div_lt_one {x y z w : Ω} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) (hxz : ‖x - z‖ < 1) (hyw : ‖y - w‖ < 1)
    (hz : ‖z‖ ≤ 1) : ‖x / y - z / w‖ < 1 := by
  have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; exact zero_ne_one hy
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw
  have e : x / y - z / w = ((x - z) * w + z * (w - y)) / (y * w) := by field_simp; ring
  rw [e, norm_div, norm_mul, hy, hw, mul_one, div_one]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, hw, mul_one]; exact hxz
  · rw [norm_mul, norm_sub_rev]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hz) hyw

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) : ‖x‖ = 1 := by
  have e : x = y + (x - y) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hy]; exact ne_of_gt h), hy,
    max_eq_left (by rw [hy] at *; exact h.le)]

theorem norm_le_one_of_norm_sub_lt_one {x y : Ω} (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : ‖x‖ ≤ 1 := by
  have e : x = y + (x - y) := by ring
  rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy h.le)

theorem norm_lt_one_of_norm_sub_lt_one {x y : Ω} (hy : ‖y‖ < 1) (h : ‖x - y‖ < 1) : ‖x‖ < 1 := by
  have e : x = y + (x - y) := by ring
  rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hy h)

theorem centerSubalgebraAdjoin_le_append (Z : GaussExtension Y) : centerSubalgebraSupAdjoin Z.R₁ a ≤ centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c) := by
  refine centerSubalgebra_mono (sup_le_sup_left (Algebra.adjoin_mono ?_) _)
  rintro _ ⟨i, rfl⟩
  exact ⟨Fin.castAdd X.e i, by simp⟩

theorem exists_isPoint_extension_near [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (hB : IsLargeHahnField k Ω) (E : InvariantHenselization Z g)
    (σ₀ : E.S →ₐ[k] Ω) (h₀ : E.IsPoint σ₀) (h₀' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin σ₀))
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hs : IsInUnitBallOf Z.R₁.x (E.restrictToAdjoin σ₀) π) (t : Fin X.e → Ω)
    (ht : ∀ i, ‖t i - σ₀ (E.parameter i)‖ < 1) :
    ∃ σ, E.IsPoint σ ∧ E.restrictToAdjoin σ = π ∧ (∀ i, σ (E.parameter i) = t i) ∧ ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖σ f - σ₀ f‖ ≤ θ := by
  classical
  have hB'S : (Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) : Subalgebra k Ω) ≤ E.S :=
    (MonomialElements.le_centerSubalgebra _).trans E.TS
  have hRL : ∀ f ∈ Z.R₁.R, f ∈ Z.Qb.fieldRange := fun f hf => MonomialElements.mem_of_mem_centerRing Z.R₁ hf
  have hπpt : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π := isCentredPoint_of_isInUnitBallOf h₀' hs
  let P : Z.R₁.R →ₐ[k] Ω := π.comp (Subalgebra.inclusion (centerRing_chart_le_centerSubalgebraAdjoin Z))
  let v : Fin (N + X.e) → Ω := Fin.append (fun i => π ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩) t
  let φ := MonomialElements.pointOnAdjoin Z.R₁.R hRL (isGaussTuple_append_of_gaussExtension Z) P v
  let ψ₀ : (Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) : Subalgebra k Ω) →ₐ[k] Ω :=
    σ₀.comp (Subalgebra.inclusion hB'S)
  have hφ_val : ∀ (h : (Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) : Subalgebra k Ω))
      (Pg : MvPolynomial (Fin (N + X.e)) Z.R₁.R), (h : Ω) = eval₂ (Z.R₁.R.val : Z.R₁.R →+* Ω) (Fin.append a Y.c) Pg →
      φ h = eval₂ (P : Z.R₁.R →+* Ω) v Pg := fun h Pg hPg => MonomialElements.pointOnAdjoin_eq_eval₂ Z.R₁.R hRL (isGaussTuple_append_of_gaussExtension Z) P v h Pg hPg
  have hσ0le : ∀ f, ‖σ₀ f‖ ≤ 1 := fun f => (h₀.1 f).1
  have hvle : ∀ i, ‖v i‖ ≤ 1 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [v, Fin.append_left]; exact (hπpt.1 _).1
    · simp only [v, Fin.append_right]; exact norm_le_one_of_norm_sub_lt_one (hσ0le _) (ht i)
  have hclose : ∀ h, ‖φ h - ψ₀ h‖ < 1 := by
    intro h
    obtain ⟨Pg, hPg⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin Z.R₁.R (Fin.append a Y.c) h.2
    rw [hφ_val h Pg hPg, algHom_sup_adjoin_apply_eq_eval₂ ψ₀ h Pg hPg]
    have hP1 : ∀ r, ‖(P : Z.R₁.R →+* Ω) r - ((ψ₀ : _ →+* Ω).comp (Subalgebra.inclusion
        (le_sup_left : Z.R₁.R ≤ Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)))).toRingHom) r‖ < 1 :=
      fun r => norm_sub_lt_one_of_isInUnitBallOf hs _
    refine norm_eval₂_sub_eval₂_lt_one (P : Z.R₁.R →+* Ω) ((ψ₀ : _ →+* Ω).comp (Subalgebra.inclusion
        (le_sup_left : Z.R₁.R ≤ Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)))).toRingHom) v
      (fun i => ψ₀ ⟨Fin.append a Y.c i, (le_sup_right : Algebra.adjoin k (Set.range (Fin.append a Y.c)) ≤ _)
        (Algebra.subset_adjoin ⟨i, rfl⟩)⟩) hP1 (fun r => hσ0le _) hvle (fun i => hσ0le _) (fun i => ?_) Pg
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [v, Fin.append_left]
        show ‖π _ - σ₀ _‖ < 1
        have := norm_sub_lt_one_of_isInUnitBallOf hs ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩
        convert this using 3
        exact congrArg σ₀ (Subtype.ext rfl)
      · simp only [v, Fin.append_right]
        exact ht i
  have hφne : ∀ h : (Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) : Subalgebra k Ω),
      ‖(h : Ω)‖₊ = 1 → φ h ≠ 0 := by
    intro h h1
    have h1' : ‖(h : Ω)‖ = 1 := by
      have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h1; simpa using this
    have hu : ‖ψ₀ h‖ = 1 := norm_apply_eq_one_of_norm_eq_one E σ₀ h₀ h (hB'S h.2) h1'
    have := norm_eq_one_of_norm_sub_lt_one hu (hclose h)
    intro h0; rw [h0, norm_zero] at this; exact zero_ne_one this
  obtain ⟨φ', hφ'⟩ := MonomialElements.exists_extend_to_centerSubalgebra _ φ hφne
  have hcl' : ∀ z : centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c), ‖φ' z - σ₀ ⟨z, E.TS z.2⟩‖ < 1 := by
    intro z
    obtain ⟨n₁, hn, d, hd, hd1, hz⟩ := z.2
    have hd1' : ‖d‖ = 1 := by
      have := congrArg (fun r : ℝ≥0 => (r : ℝ)) hd1; simpa [normValuation_apply] using this
    have hd0 : d ≠ 0 := by intro h; rw [h, norm_zero] at hd1'; exact zero_ne_one hd1'
    let nB : (Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) : Subalgebra k Ω) := ⟨n₁, hn⟩
    let dB : (Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) : Subalgebra k Ω) := ⟨d, hd⟩
    have hm : z * Subalgebra.inclusion (MonomialElements.le_centerSubalgebra _) dB = Subalgebra.inclusion (MonomialElements.le_centerSubalgebra _) nB :=
      Subtype.ext (by simp [nB, dB, hz, hd0])
    have e1 : φ' z * φ dB = φ nB := by rw [← hφ' dB, ← hφ' nB, ← map_mul, hm]
    have hmS : (⟨z, E.TS z.2⟩ : E.S) * ⟨d, hB'S hd⟩ = ⟨n₁, hB'S hn⟩ := Subtype.ext (by simp [hz, hd0])
    have e2 : σ₀ ⟨z, E.TS z.2⟩ * ψ₀ dB = ψ₀ nB := by
      show _ = σ₀ ⟨n₁, hB'S hn⟩
      rw [← hmS, map_mul]; rfl
    have hψd : ‖ψ₀ dB‖ = 1 := norm_apply_eq_one_of_norm_eq_one E σ₀ h₀ d (hB'S hd) hd1'
    have hφd : ‖φ dB‖ = 1 := norm_eq_one_of_norm_sub_lt_one hψd (hclose dB)
    have hφd0 : φ dB ≠ 0 := by intro h; rw [h, norm_zero] at hφd; exact zero_ne_one hφd
    have hψd0 : ψ₀ dB ≠ 0 := by intro h; rw [h, norm_zero] at hψd; exact zero_ne_one hψd
    rw [eq_div_of_mul_eq hφd0 e1, eq_div_of_mul_eq hψd0 e2]
    exact norm_div_sub_div_lt_one hφd hψd (hclose nB) (hclose dB) (hσ0le _)
  have hφpt : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c)) ![] φ' := by
    refine ⟨fun z => ⟨norm_le_one_of_norm_sub_lt_one (hσ0le _) (hcl' z), fun hz => norm_lt_one_of_norm_sub_lt_one ?_ (hcl' z)⟩,
      fun i => Fin.elim0 i⟩
    exact (h₀.1 ⟨z, E.TS z.2⟩).2 hz
  have hCS : E.C.R ≤ E.S := by rw [E.hC]; exact E.TS
  have hSS : (E.S : Set Ω) = localHenselization Y.pushedGround (normValuation Ω) E.C.R := by rw [E.hC]; exact E.hS
  have hPointsExtendChart := pointsExtendToHenselization (k := k) (Ω := Ω) (normValuation_algebraMap_eq_one hB) _ _ E.C E.G E.full E.S hCS hSS
  let φC : E.C.R →ₐ[k] Ω := φ'.comp (Subalgebra.inclusion E.hC.le)
  have hφC : IsCentredPoint E.C.R ![] φC :=
    ⟨fun z => hφpt.1 (Subalgebra.inclusion E.hC.le z), fun i => Fin.elim0 i⟩
  obtain ⟨σ, ⟨hσpt, hσc⟩, -⟩ := hPointsExtendChart.1 φC hφC
  have hσv : ∀ z : centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c), σ ⟨z, E.TS z.2⟩ = φ' z := by
    intro z
    have := DFunLike.congr_fun hσc ⟨z, by rw [E.hC]; exact z.2⟩
    exact this
  have hnear : ∀ f, ‖σ f - σ₀ f‖ < 1 := by
    refine (hPointsExtendChart.2.1 σ₀ h₀ σ hσpt).1 (fun f => ?_)
    have := hcl' ⟨f, E.hC ▸ f.2⟩
    rw [← hσv] at this
    exact this
  suffices H : E.restrictToAdjoin σ = π ∧ ∀ i, σ (E.parameter i) = t i by
    refine ⟨σ, hσpt, H.1, H.2, exists_lt_one_norm_sub_le_of_le_on_subfield E.C E.G E.full E.S hSS hCS σ₀ σ h₀ hσpt hnear ?_⟩
    obtain ⟨θ, h1, h2⟩ := hs.1
    refine ⟨θ, h1, fun f hf => ?_⟩
    have := h2 ⟨f, centerRing_chart_le_centerSubalgebraAdjoin Z (mem_centerRing_of_isCenterOfFiniteType Z.chart_isCenterOfFiniteType _ hf)⟩
    rw [← H.1] at this
    exact this
  refine ⟨?_, fun i => ?_⟩
  · have hall : ∀ z ∈ centerSubalgebraSupAdjoin Z.R₁ a, z ∈ equalizerSubalgebra (φ'.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_append Z))) π := by
      refine mem_equalizerSubalgebra_of_centerSubalgebra (π := φ'.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_append Z))) (π' := π) rfl
        (sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_))
      · refine (mem_equalizerSubalgebra _ _).2 ⟨centerRing_chart_le_centerSubalgebraAdjoin Z hf, ?_⟩
        have hfB : f ∈ (Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) : Subalgebra k Ω) :=
          (le_sup_left : Z.R₁.R ≤ _) hf
        have e := hφ' ⟨f, hfB⟩
        rw [hφ_val ⟨f, hfB⟩ (MvPolynomial.C ⟨f, hf⟩) (by simp)] at e
        simp only [eval₂_C] at e
        exact e
      · rintro _ ⟨i, rfl⟩
        refine (mem_equalizerSubalgebra _ _).2 ⟨apply_mem_centerSubalgebraAdjoin Z.R₁ i, ?_⟩
        have haB : a i ∈ (Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) : Subalgebra k Ω) :=
          (le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin ⟨Fin.castAdd X.e i, by simp⟩)
        have e := hφ' ⟨a i, haB⟩
        rw [hφ_val ⟨a i, haB⟩ (MvPolynomial.X (Fin.castAdd X.e i)) (by simp)] at e
        simp only [eval₂_X, v, Fin.append_left] at e
        exact e
    ext f
    obtain ⟨hf, e⟩ := (mem_equalizerSubalgebra _ _).1 (hall f f.2)
    rw [InvariantHenselization.restrictToAdjoin_apply]
    have := hσv ⟨f, centerSubalgebraAdjoin_le_append Z f.2⟩
    exact this.trans e
  · have hcB : Y.c i ∈ (Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) : Subalgebra k Ω) :=
      (le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin ⟨Fin.natAdd N i, by simp⟩)
    have e := hφ' ⟨Y.c i, hcB⟩
    rw [hφ_val ⟨Y.c i, hcB⟩ (MvPolynomial.X (Fin.natAdd N i)) (by simp)] at e
    simp only [eval₂_X, v, Fin.append_right] at e
    have := hσv ⟨Y.c i, MonomialElements.le_centerSubalgebra _ hcB⟩
    exact this.trans e

end
end CompatibleAutomorphisms
end ChartDynamics
end Desingularization.LogResolution.PushedBall
