import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalizationOfUnitAdjoin
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PrincipalNormalizedBlowups
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem wallIsBlowupOfPullback_of_wallIdealsPrincipal (hWP : WallIdealsPrincipal k) (hTP : WallPointIsTorsorLocalization k) (hCF : CubeProperties k) (hb : SubalgebraSpecProperties k)
    (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hn : NormalizedBlowupProperties k) : WallIsBlowupOfPullback k := by
  intro A B i μ N M a b Ξ hcube hM ha hbS hΞ r hr hall R' hR'
  have hAX : IsNormalSeparatedVariety A.space := A.F.var
  have hBX : IsNormalSeparatedVariety B.space := B.F.var
  have hΞI : IsCoherentIdeal B.space Ξ := hΞ.1.1
  have hR'nbl : R' ∈ normalizedBlowup B.space Ξ := hR'.1
  obtain ⟨C0, hC0, hR'C0, -⟩ := hv.pt (hn.var hBX hΞI).1 hR'nbl
  obtain ⟨hloc, hnorm, -⟩ := hb.pt ⟨C0, hC0, hR'C0⟩
  obtain ⟨R, hRX, -, -, -, -, -, -, hR'R⟩ := hR'nbl
  have hRX' : R ∈ monomialCube i A.F.X A.F.π (fun _ : Unit => μ) (fun _ => N) := hcube.X_eq ▸ hRX
  obtain ⟨R1', hR1'X, hRR1', -⟩ := hRX'
  obtain ⟨R1, hR1X, h, hh, hh0, D, hD, hRqD, hRqR1⟩ := hall R' hR'
  subst hD
  have hlocq : IsLocalSubalgebra (R'.comap i) := isLocalSubalgebra_comap i hloc
  have h1 : Dominates R' (R1.map i) := dominates_map_of_dominates_comap i hRqR1
  have hR1eq : R1' = R1 :=
    hv.dom_eq hAX hR1'X hR1X hlocq (dominates_comap_of_dominates_map i (dominates_trans hR'R hRR1')) hRqR1
  have hRR1 : Dominates R (R1.map i) := hR1eq ▸ hRR1'
  obtain ⟨f, g, hf0, hg0, hfa, hgb, hu, hpa, hpb⟩ :=
    hWP A B i μ N M a b Ξ hcube hM ha hbS hΞ R' hR'
  have hpa' : spanIn (R'.comap i) (a R1) = spanIn (R'.comap i) {f} :=
    (hI.pull_at hAX hR1X hlocq hRqR1).symm.trans hpa
  have hpb' : spanIn (R'.comap i) (b R1) = spanIn (R'.comap i) {g} :=
    (hI.pull_at hAX hR1X hlocq hRqR1).symm.trans hpb
  obtain ⟨f₁, hf₁a, hf₁0, hf₁⟩ := hb.gen_of_princ hlocq hf0 hpa'
  obtain ⟨g₁, hg₁b, hg₁0, hg₁⟩ := hb.gen_of_princ hlocq hg0 hpb'
  have hUf : IsUnitIn R' (i (f₁ / f)) :=
    (isUnitIn_comap_iff i R' _).1 (isUnitIn_div_of_spanIn_eq hf₁0 hf0 (hf₁.symm.trans hpa'))
  have hUg : IsUnitIn R' (i (g₁ / g)) :=
    (isUnitIn_comap_iff i R' _).1 (isUnitIn_div_of_spanIn_eq hg₁0 hg0 (hg₁.symm.trans hpb'))
  have hif0 : i f ≠ 0 := (map_ne_zero i).2 hf0
  have hig0 : i g ≠ 0 := (map_ne_zero i).2 hg0
  have hif₁0 : i f₁ ≠ 0 := (map_ne_zero i).2 hf₁0
  have hig₁0 : i g₁ ≠ 0 := (map_ne_zero i).2 hg₁0
  have hih0 : i h ≠ 0 := (map_ne_zero i).2 hh0
  have hfa₁ : pullbackIdeal i A.space a R' = spanIn R' {i f₁} := by
    rw [hfa, spanIn_singleton_eq_unit_mul hUf, map_div₀, div_mul_cancel₀ _ hif0]
  have hgb₁ : pullbackIdeal i A.space b R' = spanIn R' {i g₁} := by
    rw [hgb, spanIn_singleton_eq_unit_mul hUg, map_div₀, div_mul_cancel₀ _ hig0]
  have hu₁ : IsUnitIn R' (μ ^ M * i g₁ / i f₁) := by
    have e : μ ^ M * i g₁ / i f₁ = (μ ^ M * i g / i f) * i (g₁ / g) * (i (f₁ / f))⁻¹ := by
      rw [map_div₀, map_div₀]
      field_simp
    rw [e]
    exact isUnitIn_mul (isUnitIn_mul hu hUg) (isUnitIn_inv hUf)
  have hT := hTP A B i μ N M a b Ξ hcube hM ha hbS hΞ R' hR' f₁ g₁ hfa₁ hgb₁ hu₁
  have hCFi := hCF A B i Unit (fun _ => μ) (fun _ => N) hcube
  have hIr : IsCoherentIdeal B.space (pullbackIdeal i A.space r) := (hCFi.2.2.2.1 r hr).1.1
  have hIa : IsCoherentIdeal B.space (pullbackIdeal i A.space a) := (hCFi.2.2.2.1 a ha).1.1
  have hIb : IsCoherentIdeal B.space (pullbackIdeal i A.space b) := (hCFi.2.2.2.1 b hbS).1.1
  have hIμ : IsCoherentIdeal B.space (principalIdeal μ) := ((hCFi.2.2.2.2.2.1 ()).1).1.1
  have ep : (powIdeal (principalIdeal μ) M : IdealSheaf k B.K) = principalIdeal (μ ^ M) := by
    funext R0
    simp only [powIdeal, principalIdeal, spanIn, Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]
  have hIμM : IsCoherentIdeal B.space (principalIdeal (μ ^ M)) := ep ▸ (hI.ops hIμ hIμ).2.2.1 M
  have hIW : IsCoherentIdeal B.space (wallIdeal i A.space μ M a b) := (hI.ops (hI.ops hIμM hIb).1 hIa).2.1
  have hJ'I : IsCoherentIdeal B.space (mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b)) := (hI.ops hIr hIW).1
  obtain ⟨C, hC, hRC, hCX⟩ := hv.pt hBX hRX
  obtain ⟨S, hSf, hSC, -, hSgen⟩ := hJ'I C hC hCX
  have hgen : ∀ (J : IdealSheaf k A.K) (x : A.K), x ∈ J R1 → i x ∈ pullbackIdeal i A.space J R := fun J x hx =>
    subset_spanIn ⟨R1, hR1X, hRR1, x, hx, rfl⟩
  have hW1 : ∀ x ∈ pullbackIdeal i A.space a R, x ∈ wallIdeal i A.space μ M a b R := fun x hx =>
    subset_spanIn (Or.inr hx)
  have hW2 : ∀ x ∈ mulIdeal (principalIdeal (μ ^ M)) (pullbackIdeal i A.space b) R, x ∈ wallIdeal i A.space μ M a b R :=
    fun x hx => subset_spanIn (Or.inl hx)
  have hJ'gen : ∀ p ∈ pullbackIdeal i A.space r R, ∀ q ∈ wallIdeal i A.space μ M a b R,
      p * q ∈ mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b) R := fun p hp q hq =>
    subset_spanIn ⟨p, hp, q, hq, rfl⟩
  have hwW : μ ^ M * i g₁ ∈ wallIdeal i A.space μ M a b R :=
    hW2 _ (subset_spanIn ⟨μ ^ M, subset_spanIn rfl, i g₁, hgen b g₁ hg₁b, rfl⟩)
  have hj : i h * i f₁ ∈ mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b) R :=
    hJ'gen _ (hgen r h hh) _ (hW1 _ (hgen a f₁ hf₁a))
  have hDRq : _ ≤ R'.comap i := ((hb.spec_iff).1 hRqD).2.1
  have hpr : pullbackIdeal i A.space r R ⊆ spanIn R' {i h} := by
    refine pullbackIdeal_subset_span_singleton hv i hAX r hR1X hlocq h1 hR'R (fun f' hf' => ?_)
    rw [mem_spanIn_singleton_iff_div_mem hih0, ← map_div₀]
    exact hDRq (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f', hf', rfl⟩)))
  have hqw : wallIdeal i A.space μ M a b R ⊆ spanIn R' {i f₁} := by
    refine spanIn_subset_spanIn hR'R.1 ?_
    rintro q (hq | hq)
    · refine spanIn_subset_spanIn hR'R.1 ?_ hq
      rintro _ ⟨c, hc, d, hd, rfl⟩
      have hc' : c ∈ spanIn R' {μ ^ M} := spanIn_subset_spanIn hR'R.1 subset_spanIn hc
      have hd' : d ∈ spanIn R' {i g₁} := hgb₁ ▸ pullbackIdeal_subset_of_dominates i A.space b hR'R hd
      have hw : spanIn R' {i f₁} = spanIn R' {μ ^ M * i g₁} :=
        (spanIn_singleton_eq_unit_mul hu₁).trans (by rw [div_mul_cancel₀ _ hif₁0])
      rw [hw]
      exact mul_mem_spanIn_singleton_mul hc' hd'
    · exact hfa₁ ▸ pullbackIdeal_subset_of_dominates i A.space a hR'R hq
  have hJ : mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b) R ⊆ spanIn R' {i h * i f₁} := by
    refine spanIn_subset_spanIn hR'R.1 ?_
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact mul_mem_spanIn_singleton_mul (hpr hp) (hqw hq)
  refine mem_normalizedBlowup_of_le_span_singleton hb hn hBX hC hCX hRC ⟨hSC, hSgen⟩ hSf hR'R hloc hnorm hj
    (mul_ne_zero hih0 hif₁0) hJ hT
    (fun Q hRQ hQn hdQ hJQ =>
      normalization_adjoin_unit_le hb i hRqD hRR1.1 hRQ hQn hdQ (mul_ne_zero hih0 hif₁0) hJQ ?_ ?_ hu₁)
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
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
