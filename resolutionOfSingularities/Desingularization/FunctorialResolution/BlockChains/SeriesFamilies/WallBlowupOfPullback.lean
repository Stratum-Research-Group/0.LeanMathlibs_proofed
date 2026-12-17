import Desingularization.SemistableReduction.SeriesFamilies.WallBlowupOfPullback
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WallQuotientDefs
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallFamilies.NormalizedBlowupDomination
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallIsBlowupOfPullback (hWP : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIdealsPrincipal k) (hTP : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallPointIsTorsorLocalization k) (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (hb : SubalgebraSpectrumProperties k)
    (hv : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hn : NormalizedBlowupChartDescription k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIsBlowupOfPullback k := by
  intro A B i μ N M a b Ξ hcube hM ha hbS hΞ r hr hall R' hR'
  have hAX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hBX : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hΞI : Desingularization.LogRegularModels.IsCoherentIdeal B.space Ξ := hΞ.1.1
  have hR'nbl : R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space Ξ := hR'.1
  obtain ⟨C0, hC0, hR'C0, -⟩ := hv.pt (hn.var hBX hΞI).1 hR'nbl
  obtain ⟨hloc, hnorm, -⟩ := hb.pt ⟨C0, hC0, hR'C0⟩
  obtain ⟨R, hRX, -, -, -, -, -, -, hR'R⟩ := hR'nbl
  have hRX' : R ∈ cubeExtensionSpace i A.F.X A.F.π (fun _ : Unit => μ) (fun _ => N) := hcube.X_eq ▸ hRX
  obtain ⟨R1', hR1'X, hRR1', -⟩ := hRX'
  obtain ⟨R1, hR1X, h, hh, hh0, D, hD, hRqD, hRqR1⟩ := hall R' hR'
  subst hD
  have hlocq : IsLocalSubalgebra (R'.comap i) := isLocalSubalgebra_comap i hloc
  have h1 : Desingularization.LogRegularModels.Dominates R' (R1.map i) := dominates_map_of_dominates_comap i hRqR1
  have hR1eq : R1' = R1 :=
    hv.dom_eq hAX hR1'X hR1X hlocq (dominates_comap_of_dominates_map i (dominates_trans hR'R hRR1')) hRqR1
  have hRR1 : Desingularization.LogRegularModels.Dominates R (R1.map i) := hR1eq ▸ hRR1'
  obtain ⟨f, g, hf0, hg0, hfa, hgb, hu, hpa, hpb⟩ :=
    hWP A B i μ N M a b Ξ hcube hM ha hbS hΞ R' hR'
  have hpa' : Desingularization.LogRegularModels.spanIn (R'.comap i) (a R1) = Desingularization.LogRegularModels.spanIn (R'.comap i) {f} :=
    (hI.pull_at hAX hR1X hlocq hRqR1).symm.trans hpa
  have hpb' : Desingularization.LogRegularModels.spanIn (R'.comap i) (b R1) = Desingularization.LogRegularModels.spanIn (R'.comap i) {g} :=
    (hI.pull_at hAX hR1X hlocq hRqR1).symm.trans hpb
  obtain ⟨f₁, hf₁a, hf₁0, hf₁⟩ := hb.gen_of_princ hlocq hf0 hpa'
  obtain ⟨g₁, hg₁b, hg₁0, hg₁⟩ := hb.gen_of_princ hlocq hg0 hpb'
  have hUf : Desingularization.LogRegularModels.IsUnitIn R' (i (f₁ / f)) :=
    (isUnit_comap_iff i R' _).1 (isUnit_div_of_spanIn_singleton_eq hf₁0 hf0 (hf₁.symm.trans hpa'))
  have hUg : Desingularization.LogRegularModels.IsUnitIn R' (i (g₁ / g)) :=
    (isUnit_comap_iff i R' _).1 (isUnit_div_of_spanIn_singleton_eq hg₁0 hg0 (hg₁.symm.trans hpb'))
  have hif0 : i f ≠ 0 := (map_ne_zero i).2 hf0
  have hig0 : i g ≠ 0 := (map_ne_zero i).2 hg0
  have hif₁0 : i f₁ ≠ 0 := (map_ne_zero i).2 hf₁0
  have hig₁0 : i g₁ ≠ 0 := (map_ne_zero i).2 hg₁0
  have hih0 : i h ≠ 0 := (map_ne_zero i).2 hh0
  have hfa₁ : pullAlong i A.space a R' = Desingularization.LogRegularModels.spanIn R' {i f₁} := by
    rw [hfa, spanIn_singleton_eq_unit_mul hUf, map_div₀, div_mul_cancel₀ _ hif0]
  have hgb₁ : pullAlong i A.space b R' = Desingularization.LogRegularModels.spanIn R' {i g₁} := by
    rw [hgb, spanIn_singleton_eq_unit_mul hUg, map_div₀, div_mul_cancel₀ _ hig0]
  have hu₁ : Desingularization.LogRegularModels.IsUnitIn R' (μ ^ M * i g₁ / i f₁) := by
    have e : μ ^ M * i g₁ / i f₁ = (μ ^ M * i g / i f) * i (g₁ / g) * (i (f₁ / f))⁻¹ := by
      rw [map_div₀, map_div₀]
      field_simp
    rw [e]
    exact isUnit_mul (isUnit_mul hu hUg) (isUnit_inv hUf)
  have hT := hTP A B i μ N M a b Ξ hcube hM ha hbS hΞ R' hR' f₁ g₁ hfa₁ hgb₁ hu₁
  have hCFi := hCF A B i Unit (fun _ => μ) (fun _ => N) hcube
  have hIr : Desingularization.LogRegularModels.IsCoherentIdeal B.space (pullAlong i A.space r) := (hCFi.2.2.2.1 r hr).1.1
  have hIa : Desingularization.LogRegularModels.IsCoherentIdeal B.space (pullAlong i A.space a) := (hCFi.2.2.2.1 a ha).1.1
  have hIb : Desingularization.LogRegularModels.IsCoherentIdeal B.space (pullAlong i A.space b) := (hCFi.2.2.2.1 b hbS).1.1
  have hIμ : Desingularization.LogRegularModels.IsCoherentIdeal B.space (principalIdeal μ) := ((hCFi.2.2.2.2.2.1 ()).1).1.1
  have ep : (powIdeal (principalIdeal μ) M : Desingularization.LogRegularModels.IdealSheaf k B.K) = principalIdeal (μ ^ M) := by
    funext R0
    simp only [powIdeal, principalIdeal, Desingularization.LogRegularModels.spanIn, Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]
  have hIμM : Desingularization.LogRegularModels.IsCoherentIdeal B.space (principalIdeal (μ ^ M)) := ep ▸ (hI.ops hIμ hIμ).2.2.1 M
  have hIW : Desingularization.LogRegularModels.IsCoherentIdeal B.space (wallIdeal i A.space μ M a b) := (hI.ops (hI.ops hIμM hIb).1 hIa).2.1
  have hJ'I : Desingularization.LogRegularModels.IsCoherentIdeal B.space (mulIdeal (pullAlong i A.space r) (wallIdeal i A.space μ M a b)) := (hI.ops hIr hIW).1
  obtain ⟨C, hC, hRC, hCX⟩ := hv.pt hBX hRX
  obtain ⟨S, hSf, hSC, -, hSgen⟩ := hJ'I C hC hCX
  have hgen : ∀ (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (x : A.K), x ∈ J R1 → i x ∈ pullAlong i A.space J R := fun J x hx =>
    subset_spanIn ⟨R1, hR1X, hRR1, x, hx, rfl⟩
  have hW1 : ∀ x ∈ pullAlong i A.space a R, x ∈ wallIdeal i A.space μ M a b R := fun x hx =>
    subset_spanIn (Or.inr hx)
  have hW2 : ∀ x ∈ mulIdeal (principalIdeal (μ ^ M)) (pullAlong i A.space b) R, x ∈ wallIdeal i A.space μ M a b R :=
    fun x hx => subset_spanIn (Or.inl hx)
  have hJ'gen : ∀ p ∈ pullAlong i A.space r R, ∀ q ∈ wallIdeal i A.space μ M a b R,
      p * q ∈ mulIdeal (pullAlong i A.space r) (wallIdeal i A.space μ M a b) R := fun p hp q hq =>
    subset_spanIn ⟨p, hp, q, hq, rfl⟩
  have hwW : μ ^ M * i g₁ ∈ wallIdeal i A.space μ M a b R :=
    hW2 _ (subset_spanIn ⟨μ ^ M, subset_spanIn rfl, i g₁, hgen b g₁ hg₁b, rfl⟩)
  have hj : i h * i f₁ ∈ mulIdeal (pullAlong i A.space r) (wallIdeal i A.space μ M a b) R :=
    hJ'gen _ (hgen r h hh) _ (hW1 _ (hgen a f₁ hf₁a))
  have hDRq : _ ≤ R'.comap i := ((hb.spec_iff).1 hRqD).2.1
  have hpr : pullAlong i A.space r R ⊆ Desingularization.LogRegularModels.spanIn R' {i h} := by
    refine pullAlong_subset_spanIn_singleton hv i hAX r hR1X hlocq h1 hR'R (fun f' hf' => ?_)
    rw [mem_spanIn_singleton_iff_div_mem hih0, ← map_div₀]
    exact hDRq (le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨f', hf', rfl⟩)))
  have hqw : wallIdeal i A.space μ M a b R ⊆ Desingularization.LogRegularModels.spanIn R' {i f₁} := by
    refine spanIn_subset_spanIn hR'R.1 ?_
    rintro q (hq | hq)
    · refine spanIn_subset_spanIn hR'R.1 ?_ hq
      rintro _ ⟨c, hc, d, hd, rfl⟩
      have hc' : c ∈ Desingularization.LogRegularModels.spanIn R' {μ ^ M} := spanIn_subset_spanIn hR'R.1 subset_spanIn hc
      have hd' : d ∈ Desingularization.LogRegularModels.spanIn R' {i g₁} := hgb₁ ▸ pullAlong_subset_of_dominates i A.space b hR'R hd
      have hw : Desingularization.LogRegularModels.spanIn R' {i f₁} = Desingularization.LogRegularModels.spanIn R' {μ ^ M * i g₁} :=
        (spanIn_singleton_eq_unit_mul hu₁).trans (by rw [div_mul_cancel₀ _ hif₁0])
      rw [hw]
      exact mul_mem_spanIn_singleton_mul hc' hd'
    · exact hfa₁ ▸ pullAlong_subset_of_dominates i A.space a hR'R hq
  have hJ : mulIdeal (pullAlong i A.space r) (wallIdeal i A.space μ M a b) R ⊆ Desingularization.LogRegularModels.spanIn R' {i h * i f₁} := by
    refine spanIn_subset_spanIn hR'R.1 ?_
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact mul_mem_spanIn_singleton_mul (hpr hp) (hqw hq)
  refine mem_normalizedBlowup_of_isGeneratedOn hb hn hBX hC hCX hRC ⟨hSC, hSgen⟩ hSf hR'R hloc hnorm hj
    (mul_ne_zero hih0 hif₁0) hJ hT
    (fun Q hRQ hQn hdQ hJQ =>
      normalize_adjoin_comap_units_le hb i hRqD hRR1.1 hRQ hQn hdQ (mul_ne_zero hih0 hif₁0) hJQ ?_ ?_ hu₁)
  · intro f' hf'
    have e : i (f' / h) * (i h * i f₁) = i f' * i f₁ := by
      rw [map_div₀]
      field_simp
    rw [e]
    exact hJ'gen _ (hgen r f' hf') _ (hW1 _ (hgen a f₁ hf₁a))
  · have e : μ ^ M * i g₁ / i f₁ * (i h * i f₁) = i h * (μ ^ M * i g₁) := by
      field_simp
    rw [e]
    exact hJ'gen _ (hgen r h hh) _ hwW
end Desingularization.SemistableReduction.BallFamilies
