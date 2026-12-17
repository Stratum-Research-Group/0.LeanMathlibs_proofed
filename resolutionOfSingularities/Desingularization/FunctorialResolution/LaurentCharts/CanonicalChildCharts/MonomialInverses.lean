import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.ColumnInvariantDirection
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.MonomialInverses
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.le_gradedChart' (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (bnd : ℕ) (c : K) (n : Fin r → ℤ) :
    R ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ bnd c n := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.map_mul_monomialInverse_mem {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {bnd : ℕ} (c : K) (n : Fin r → ℤ)
    (φ : K →+* K') (B : Set K') (ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)
    (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (hz : z ∈ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ bnd).map ψ) :
    (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ c) n ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ bnd c n) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    rw [hψ, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_monomialInverse, ← map_mul]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
  | zero => simp
  | add x y _ _ h1 h2 => rw [Subalgebra.coe_add, add_mul]; exact Subalgebra.add_mem _ h1 h2
  | smul a x _ h =>
    rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.baseChange_mono (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.le_gradedChart' R ρ bnd c n) a.2) h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.baseChange_gradedChart_le (φ : K →+* K') (hφ : ∀ c : k, φ (algebraMap k K c) = algebraMap k K' c) (B : Set K')
    (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (bnd : ℕ) (c : K) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ bnd c n) ≤ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪
      (fun z => z * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ c) n) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' ((fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ bnd : Set R)))) := by
  refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    show ofCoeff _ ∈ _
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq]
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨y, hy, rfl⟩
      · exact Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hx))
      · rw [map_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_monomialInverse]
        exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩)
    | algebraMap c =>
      rw [AddMonoidAlgebra.coe_algebraMap]
      show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (single 0 (algebraMap k K c)) ∈ _
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single, hφ]
      exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ h1 h2 => rw [map_add]; exact Subalgebra.add_mem _ h1 h2
    | mul x y _ _ h1 h2 => rw [map_mul]; exact Subalgebra.mul_mem _ h1 h2
  · rintro _ ⟨b, hb, rfl⟩
    exact Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_baseChange_of_mem hb))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.monomialInverse_mul_single {c : K} (hc : c ≠ 0) (m : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m * (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 1 := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, neg_add_cancel, inv_mul_cancel₀ hc]; rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.localization_generators {Y Y' R₁ R₂ V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Z' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    {c1 cg cg' : K} {m1 mg mg' : Fin r → ℤ} (hc1 : c1 ≠ 0) (hcg : cg ≠ 0) (hcg' : cg' ≠ 0)
    (hh1 : single m1 c1 ∈ R₁) (hV : V = Algebra.adjoin k ((R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c1 m1}))
    (hR₁Y : R₁ ≤ Y) (hR₂V : R₂ ≤ V)
    (hY' : Y' ≤ Algebra.adjoin k ((R₂ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun z => z * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cg' mg') '' Z'))
    (hZ : ∀ z ∈ Z', ∃ n : ℕ, z * single m1 c1 ^ n * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cg mg ∈ Y)
    (hg₂ : single mg' cg' ∈ Z')
    (hq : single mg cg * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cg' mg' ∈ Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ Y'))
    (hVS : V ≤ Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ Y')) :
    ∃ n₀ : ℕ, single ((n₀ + 1) • m1 + mg' - mg) (c1 ^ (n₀ + 1) * cg' * cg⁻¹) ∈ Y ∧
      Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ Y') =
        Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c1 ^ (n₀ + 1) * cg' * cg⁻¹) ((n₀ + 1) • m1 + mg' - mg)}) ∧
      single mg' cg' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cg mg ∈ Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ Y') := by
  obtain ⟨n₀, hw⟩ := hZ _ hg₂
  set h1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single m1 c1 with hh1d
  set ih1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c1 m1 with hih1d
  set g1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single mg cg
  set ig1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cg mg
  set g2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single mg' cg'
  set ig2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cg' mg'
  set t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single ((n₀ + 1) • m1 + mg' - mg) (c1 ^ (n₀ + 1) * cg' * cg⁻¹) with htd
  set it : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c1 ^ (n₀ + 1) * cg' * cg⁻¹) ((n₀ + 1) • m1 + mg' - mg) with hitd
  have u1 : ih1 * h1 = 1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.monomialInverse_mul_single hc1 m1
  have ug1 : ig1 * g1 = 1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.monomialInverse_mul_single hcg mg
  have ug2 : ig2 * g2 = 1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.monomialInverse_mul_single hcg' mg'
  have hct : c1 ^ (n₀ + 1) * cg' * cg⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc1) hcg') (inv_ne_zero hcg)
  have ut : it * t = 1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.monomialInverse_mul_single hct _
  have et : t = h1 * (g2 * h1 ^ n₀ * ig1) := by
    simp only [htd, hh1d, g2, ig1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_pow, single_mul_single]
    congr 1
    · ext D; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply]; push_cast; ring
    · ring
  have ht : t ∈ Y := by rw [et]; exact Y.mul_mem (hR₁Y hh1) hw
  set T := Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {it})
  set U := Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ Y')
  have hitT : it ∈ T := Algebra.subset_adjoin (Or.inr rfl)
  have hYT : ∀ y ∈ Y, y ∈ T := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have hih1T : ih1 ∈ T := by
    have e : ih1 = (g2 * h1 ^ n₀ * ig1) * it := by
      linear_combination (-ih1) * ut + (ih1 * it) * et + (g2 * h1 ^ n₀ * ig1 * it) * u1
    rw [e]; exact T.mul_mem (hYT _ hw) hitT
  have hVT : V ≤ T := by
    rw [hV]; refine Algebra.adjoin_le (Set.union_subset (fun y hy => hYT y (hR₁Y hy)) ?_)
    rw [Set.singleton_subset_iff]; exact hih1T
  have hh1T : h1 ∈ T := hVT (hV ▸ Algebra.subset_adjoin (Or.inl hh1))
  have hq12T : g1 * ig2 ∈ T := by
    have e : g1 * ig2 = h1 ^ (n₀ + 1) * it := by
      linear_combination (-(g1 * ig2)) * ut + (g1 * ig2 * it) * et + (it * h1 ^ (n₀ + 1) * ig1 * g1) * ug2 +
        (it * h1 ^ (n₀ + 1)) * ug1
    rw [e]; exact T.mul_mem (T.pow_mem hh1T _) hitT
  have hY'T : Y' ≤ T := by
    refine le_trans hY' (Algebra.adjoin_le (Set.union_subset (fun y hy => hVT (hR₂V hy)) ?_))
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨n, hn⟩ := hZ z hz
    have hp : (ih1 * h1) ^ n = 1 := by rw [u1, one_pow]
    have e : z * ig2 = (z * h1 ^ n * ig1) * ih1 ^ n * (g1 * ig2) := by
      linear_combination (-(z * ig2 * ig1 * g1)) * hp + (-(z * ig2)) * ug1
    show z * ig2 ∈ T
    rw [e]; exact T.mul_mem (T.mul_mem (hYT _ hn) (T.pow_mem hih1T _)) hq12T
  have hih1U : ih1 ∈ U := hVS (hV ▸ Algebra.subset_adjoin (Or.inr rfl))
  refine ⟨n₀, ht, le_antisymm (Algebra.adjoin_le (Set.union_subset hYT hY'T))
    (Algebra.adjoin_le (Set.union_subset (fun y hy => Algebra.subset_adjoin (Or.inl hy)) ?_)), ?_⟩
  · rw [Set.singleton_subset_iff]
    have hp0 : (ih1 * h1) ^ (n₀ + 1) = 1 := by rw [u1, one_pow]
    have e : it = ih1 ^ (n₀ + 1) * (g1 * ig2) := by
      linear_combination (-(it * ig1 * g1 * ig2 * g2)) * hp0 + (-(it * ig1 * g1)) * ug2 + (-it) * ug1 +
        (-(ih1 ^ (n₀ + 1) * g1 * ig2 * it)) * et + (ih1 ^ (n₀ + 1) * g1 * ig2) * ut
    show it ∈ U
    rw [e]; exact U.mul_mem (U.pow_mem hih1U _) hq
  · have hpn : (ih1 * h1) ^ n₀ = 1 := by rw [u1, one_pow]
    have e : g2 * ig1 = (g2 * h1 ^ n₀ * ig1) * ih1 ^ n₀ := by
      linear_combination (-(g2 * ig1)) * hpn
    show g2 * ig1 ∈ U
    rw [e]; exact U.mul_mem (Algebra.subset_adjoin (Or.inl hw)) (U.pow_mem hih1U _)

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.MonomialInverses
