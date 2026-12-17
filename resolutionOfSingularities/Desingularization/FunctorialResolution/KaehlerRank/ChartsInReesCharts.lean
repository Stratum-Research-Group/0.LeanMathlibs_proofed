import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.KaehlerRank.BlowupChartAlgebras
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.ChartExceptionalDivisor
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.KaehlerRank.ChartsInReesCharts
universe u

section

section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {c c' : K}
  (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1))

include hc hc' in
lemma _root_.Desingularization.FunctorialResolution.KaehlerRank.coe_el_mul_el_pow (n : ℕ) : (((Q.generator hc * Q.generator hc') ^ n : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) =
    AddMonoidAlgebra.single (n, n) ((c * c') ^ n) := by
  rw [Subalgebra.coe_pow, Subalgebra.coe_mul, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_pow]
  apply _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.addMonoidAlgebra_single_congr
  · ext <;> simp
  · rfl

lemma _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_mul_pow_eq_of_mul_invSelf_pow_eq (f : K) {x x' : K} {k k' : ℕ}
    (h : algebraMap K (Localization.Away f) x * (IsLocalization.Away.invSelf f : Localization.Away f) ^ k =
      algebraMap K (Localization.Away f) x' * (IsLocalization.Away.invSelf f : Localization.Away f) ^ k') :
    algebraMap K (Localization.Away f) (x * f ^ k') = algebraMap K (Localization.Away f) (x' * f ^ k) := by
  have h1 := _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_mul_invSelf_pow_shift f x k k'
  have h2 := _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_mul_invSelf_pow_shift f x' k' k
  rw [h1, h2, add_comm k' k] at h
  have h3 := congrArg (· * algebraMap K (Localization.Away f) f ^ (k + k')) h
  rwa [mul_assoc, mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf f : Localization.Away f), _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_self_mul_invSelf, one_pow,
    mul_one, mul_one] at h3

include hc hc' in
lemma _root_.Desingularization.FunctorialResolution.KaehlerRank.chart_el_mul_inv_pow_well_defined {k k' : ℕ} {x x' : K} (hx : x ∈ Q.piece (k, k)) (hx' : x' ∈ Q.piece (k', k'))
    (h : algebraMap K (Localization.Away (c * c')) x * (IsLocalization.Away.invSelf (c * c') : Localization.Away (c * c')) ^ k =
      algebraMap K (Localization.Away (c * c')) x' * (IsLocalization.Away.invSelf (c * c') : Localization.Away (c * c')) ^ k') :
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k =
      algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx') * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k' := by
  have h2 := _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_mul_pow_eq_of_mul_invSelf_pow_eq (c * c') h
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers (c * c')) (Localization.Away (c * c'))).1 h2
  simp only at hn
  have hSS : Q.generator hx * (Q.generator hc * Q.generator hc') ^ (k' + n) = Q.generator hx' * (Q.generator hc * Q.generator hc') ^ (k + n) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, _root_.Desingularization.FunctorialResolution.KaehlerRank.coe_el_mul_el_pow hc hc', _root_.Desingularization.FunctorialResolution.KaehlerRank.coe_el_mul_el_pow hc hc', _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    apply _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.addMonoidAlgebra_single_congr
    · ext
      · show k + (k' + n) = k' + (k + n); omega
      · show k + (k' + n) = k' + (k + n); omega
    · linear_combination hn
  have hEw : algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc') *
      IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') = 1 := IsLocalization.Away.mul_invSelf _
  have h3 := congrArg (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) hSS
  rw [map_mul, map_mul, map_pow, map_pow] at h3
  set Eb := algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')
  set w : Q.Chart hc hc' := IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')
  calc algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * w ^ k
      = (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * Eb ^ (k' + n)) * w ^ (k + k' + n) := by
        rw [show (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * Eb ^ (k' + n)) * w ^ (k + k' + n) =
          algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * w ^ k * (Eb * w) ^ (k' + n) by ring, hEw, one_pow, mul_one]
    _ = (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx') * Eb ^ (k + n)) * w ^ (k + k' + n) := by rw [h3]
    _ = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx') * w ^ k' := by
        rw [show (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx') * Eb ^ (k + n)) * w ^ (k + k' + n) =
          algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx') * w ^ k' * (Eb * w) ^ (k + n) by ring, hEw, one_pow, mul_one]

end

end

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.normalized_blowup_chart_embeds_in_rees_chart : _root_.Desingularization.FunctorialResolution.GoodSetups.NormalizedBlowupChartEmbedsInReesChart.{u} := by
  intro A K _ _ _ 𝔈 IS Q hQ c c' hc hc' hc𝔈 hc'𝔈
  classical
  have hf : c * c' ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := Submodule.mul_mem_mul hc𝔈 hc'𝔈
  have hmem : ∀ (k : ℕ) (x : K), x ∈ Q.piece (k, k) ↔ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule ((𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) ^ k) x := by
    intro k x
    rw [← SetLike.mem_coe, hQ.2 (k, k)]
    show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (𝔈 ^ (k + k) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ k) x ↔ _
    rw [mul_pow, mul_pow, ← mul_assoc, ← pow_add]
  have hrep : ∀ y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'), ∃ (k : ℕ) (x : K) (_ : x ∈ Q.piece (k, k)),
      (y : Localization.Away (c * c')) = algebraMap K (Localization.Away (c * c')) x *
        (IsLocalization.Away.invSelf (c * c') : Localization.Away (c * c')) ^ k := by
    intro y
    obtain ⟨k, x, hx, hy⟩ := (_root_.Desingularization.FunctorialResolution.KaehlerRank.mem_normalizedBlowupChartAway_iff _ hf (y : Localization.Away (c * c'))).1 y.2
    exact ⟨k, x, (hmem k x).2 hx, hy⟩
  choose kk xx hxx hyy using hrep
  let w : Q.Chart hc hc' := IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')
  let ρf : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') → Q.Chart hc hc' := fun y =>
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator (hxx y)) * w ^ kk y
  have hρ : ∀ (k : ℕ) (x : K) (hx : x ∈ Q.piece (k, k)) (y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')),
      (y : Localization.Away (c * c')) = algebraMap K (Localization.Away (c * c')) x *
        (IsLocalization.Away.invSelf (c * c') : Localization.Away (c * c')) ^ k →
      ρf y = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * w ^ k :=
    fun k x hx y hy => _root_.Desingularization.FunctorialResolution.KaehlerRank.chart_el_mul_inv_pow_well_defined hc hc' (hxx y) hx (by rw [← hyy y, hy])
  have h00 : (1 : K) ∈ Q.piece (0, 0) := Q.one_mem_piece
  have hfk : ∀ j, (c * c') ^ j ∈ Q.piece (j, j) := fun j =>
    (hmem j _).2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_of_mem (Submodule.pow_mem_pow _ hf j))
  have hshiftL := _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_mul_invSelf_pow_shift (c * c')
  let ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc' :=
    { toFun := ρf
      map_one' := by
        show ρf 1 = 1
        rw [hρ 0 1 h00 1 (by simp), pow_zero, mul_one, ← map_one (algebraMap Q.bigradedAlgebra (Q.Chart hc hc'))]
        congr 1
      map_mul' := by
        intro y₁ y₂
        show ρf (y₁ * y₂) = ρf y₁ * ρf y₂
        have hm : xx y₁ * xx y₂ ∈ Q.piece (kk y₁ + kk y₂, kk y₁ + kk y₂) := Q.mul_mem_piece _ _ _ _ (hxx y₁) (hxx y₂)
        rw [hρ _ _ hm (y₁ * y₂) (by rw [Subalgebra.coe_mul, hyy y₁, hyy y₂,
          map_mul (algebraMap K (Localization.Away (c * c'))) (xx y₁) (xx y₂), pow_add]; ring)]
        have hel : Q.generator hm = Q.generator (hxx y₁) * Q.generator (hxx y₂) := by
          apply Subtype.ext
          rw [Subalgebra.coe_mul, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial, AddMonoidAlgebra.single_mul_single]
          rfl
        rw [hel, map_mul (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')), pow_add]
        ring
      map_zero' := by
        show ρf 0 = 0
        rw [hρ 0 0 (Submodule.zero_mem _) 0 (by simp), _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedGenerator_zero Q (0, 0), map_zero, zero_mul]
      map_add' := by
        intro y₁ y₂
        show ρf (y₁ + y₂) = ρf y₁ + ρf y₂
        have ha : xx y₁ * (c * c') ^ kk y₂ ∈ Q.piece (kk y₁ + kk y₂, kk y₁ + kk y₂) :=
          Q.mul_mem_piece _ _ _ _ (hxx y₁) (hfk _)
        have hb : xx y₂ * (c * c') ^ kk y₁ ∈ Q.piece (kk y₁ + kk y₂, kk y₁ + kk y₂) := by
          rw [add_comm (kk y₁)]
          exact Q.mul_mem_piece _ _ _ _ (hxx y₂) (hfk _)
        have hs := Submodule.add_mem _ ha hb
        rw [hρ _ _ hs (y₁ + y₂) (by
          rw [Subalgebra.coe_add, hyy y₁, hyy y₂, hshiftL (xx y₁) (kk y₁) (kk y₂),
            hshiftL (xx y₂) (kk y₂) (kk y₁), add_comm (kk y₂), map_add (algebraMap K (Localization.Away (c * c'))), add_mul])]
        rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedGenerator_add Q ha hb, RingHom.map_add (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')), add_mul,
          hρ _ _ ha y₁ (by rw [hyy y₁, hshiftL (xx y₁) (kk y₁) (kk y₂)]),
          hρ _ _ hb y₂ (by rw [hyy y₂, hshiftL (xx y₂) (kk y₂) (kk y₁), add_comm (kk y₂)])] }
  refine ⟨ρ, ?_, fun k x hx y hy => hρ k x hx y hy, fun z => ⟨?_, ?_⟩⟩
  · rw [RingHom.injective_iff_map_eq_zero]
    intro y hy0
    change ρf y = 0 at hy0
    have hwu : IsUnit w := IsUnit.of_mul_eq_one (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc'))
      (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _)
    have h1 : algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator (hxx y)) = 0 := (hwu.pow _).mul_left_eq_zero.1 hy0
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (Q.generator hc * Q.generator hc')) (Q.Chart hc hc') _).1 h1
    simp only at hn
    have h2 : (c * c') ^ n * xx y = 0 := by
      have := congrArg (fun z : Q.bigradedAlgebra => (z : AddMonoidAlgebra K (ℕ × ℕ))) hn
      simp only [Subalgebra.coe_mul, _root_.Desingularization.FunctorialResolution.KaehlerRank.coe_el_mul_el_pow hc hc', _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial, AddMonoidAlgebra.single_mul_single,
        ZeroMemClass.coe_zero] at this
      exact AddMonoidAlgebra.single_eq_zero.1 this
    have h3 : algebraMap K (Localization.Away (c * c')) (xx y) = 0 :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (c * c')) (Localization.Away (c * c')) _).2 ⟨⟨_, n, rfl⟩, h2⟩
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, hyy y, h3, zero_mul]
  · rintro ⟨k, x, hx, rfl⟩
    exact ⟨⟨algebraMap K (Localization.Away (c * c')) x *
        (IsLocalization.Away.invSelf (c * c') : Localization.Away (c * c')) ^ k,
      (_root_.Desingularization.FunctorialResolution.KaehlerRank.mem_normalizedBlowupChartAway_iff _ hf _).2 ⟨k, x, (hmem k x).1 hx, rfl⟩⟩, hρ k x hx _ rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨kk y, xx y, hxx y, rfl⟩

end

end Desingularization.FunctorialResolution.KaehlerRank.ChartsInReesCharts
