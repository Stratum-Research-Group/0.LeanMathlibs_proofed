import Foliation.AllRanks.Local.Slicing.ChartLocalizationDenominators

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

section IsExtR

variable (P : SliceChoices D) {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (cmp : P.chart.R →+* ChartCompletion P.chart) (hc : IsCompletionMap P.chart cmp)
  (epsh : ChartCompletion P.chart →+* Ω) (heps : ∀ z, epsh (cmp z) = P.chart.toAmbient z)

noncomputable abbrev toLocalizedCompletion : ChartCompletion P.chart →+* localizedCompletion P.chart epsh := algebraMap (ChartCompletion P.chart) (localizedCompletion P.chart epsh)

def IsCompletionExtension (θ : Derivation k E E) (Dd : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)) : Prop :=
  ∃ s : P.chart.R, s ∉ P.chart.epsKernel ∧ (∀ z ∈ P.chart.R, (s : E) * θ z ∈ P.chart.R) ∧
    ∃ W : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), IsCompletionDerivationExtension P.chart cmp ((s : E) • θ) W ∧
      ∀ f : ChartCompletion P.chart, toLocalizedCompletion P epsh (cmp s) * Dd (toLocalizedCompletion P epsh f) = toLocalizedCompletion P epsh (W f)

variable {P cmp epsh}

include heps in
theorem isUnit_toLocalizedCompletion_of_not_mem_ttI {s : P.chart.R} (hs : s ∉ P.chart.epsKernel) : IsUnit (toLocalizedCompletion P epsh (cmp s)) :=
  isUnit_chartToLocalizedCompletion cmp epsh heps ⟨s, hs⟩

theorem isCompletionDerivationExtension_congr {V V' : Derivation k E E} (hVV : ∀ z ∈ P.chart.R, V z = V' z)
    {W : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (h : IsCompletionDerivationExtension P.chart cmp V W) : IsCompletionDerivationExtension P.chart cmp V' W := by
  intro z hz
  have hz' : V z ∈ P.chart.R := by rw [hVV z z.2]; exact hz
  rw [h z hz']
  congr 1
  exact Subtype.ext (hVV z z.2)

include hP hc heps in
theorem isCompletionExtension_unique {θ θ' : Derivation k E E} (hθθ : ∀ z ∈ P.chart.R, θ z = θ' z)
    {D₁ D₂ : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)} (h₁ : IsCompletionExtension P cmp epsh θ D₁) (h₂ : IsCompletionExtension P cmp epsh θ' D₂) :
    D₁ = D₂ := by
  obtain ⟨s₁, hs₁, hR₁, W₁, hW₁, he₁⟩ := h₁
  obtain ⟨s₂, hs₂, hR₂, W₂, hW₂, he₂⟩ := h₂
  have hA₁ : ∀ z ∈ P.chart.R, ((s₁ : E) • θ) z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact hR₁ z hz
  have hA₂ : ∀ z ∈ P.chart.R, ((s₂ : E) • θ') z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact hR₂ z hz
  have e1 := isCompletionDerivationExtension_smul P s₂ hA₁ hW₁
  have e2 := isCompletionDerivationExtension_smul P s₁ hA₂ hW₂
  have hsame : ∀ z ∈ P.chart.R, (((s₁ : P.chart.R) : E) • (((s₂ : P.chart.R) : E) • θ')) z =
      (((s₂ : P.chart.R) : E) • (((s₁ : P.chart.R) : E) • θ)) z := fun z hz => by
    simp only [Derivation.smul_apply, smul_eq_mul, hθθ z hz]; ring
  have e2' := isCompletionDerivationExtension_congr hsame e2
  have hmaps : ∀ z ∈ P.chart.R, (((s₂ : P.chart.R) : E) • (((s₁ : P.chart.R) : E) • θ)) z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact P.chart.R.mul_mem s₂.2 (hA₁ z hz)
  have hWW : cmp s₂ • W₁ = cmp s₁ • W₂ := isCompletionDerivationExtension_unique_of_holds P hP hc hmaps e1 e2'
  have hu₁ := isUnit_toLocalizedCompletion_of_not_mem_ttI heps hs₁
  have hu₂ := isUnit_toLocalizedCompletion_of_not_mem_ttI heps hs₂
  apply derivation_powerSeriesLocalization_ext
  intro f
  have k1 := congrArg (fun W : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart) => toLocalizedCompletion P epsh (W f)) hWW
  simp only [Derivation.smul_apply, smul_eq_mul, map_mul] at k1
  rw [← he₁ f, ← he₂ f] at k1
  have : toLocalizedCompletion P epsh (cmp s₁) * toLocalizedCompletion P epsh (cmp s₂) * D₁ (toLocalizedCompletion P epsh f) =
      toLocalizedCompletion P epsh (cmp s₁) * toLocalizedCompletion P epsh (cmp s₂) * D₂ (toLocalizedCompletion P epsh f) := by
    linear_combination k1
  exact ((hu₁.mul hu₂).mul_right_inj).mp this

include hP hc heps in
theorem exists_isCompletionExtension {θ : Derivation k E E} {s : P.chart.R} (hs : s ∉ P.chart.epsKernel) (hR : ∀ z ∈ P.chart.R, (s : E) * θ z ∈ P.chart.R) :
    ∃ Dd, IsCompletionExtension P cmp epsh θ Dd := by
  have hA : ∀ z ∈ P.chart.R, ((s : E) • θ) z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact hR z hz
  obtain ⟨W, hW⟩ := exists_isCompletionDerivationExtension_of_mapsTo_chartRing P hP hc hA
  have hu := isUnit_toLocalizedCompletion_of_not_mem_ttI heps hs
  refine ⟨(↑hu.unit⁻¹ : localizedCompletion P.chart epsh) • localizedDerivation (RingHom.ker epsh) W, s, hs, hR, W, hW, fun f => ?_⟩
  rw [Derivation.smul_apply, smul_eq_mul, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  exact localizedDerivation_algebraMap _ W f

include hP hc heps in

theorem isCompletionExtension_localizedDerivation_of_mapsTo {θ : Derivation k E E} (hR : ∀ z ∈ P.chart.R, θ z ∈ P.chart.R) {W : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)}
    (hW : IsCompletionDerivationExtension P.chart cmp θ W) : IsCompletionExtension P cmp epsh θ (localizedDerivation (RingHom.ker epsh) W) := by
  refine ⟨1, fun h => (isPrime_ttI P.chart).ne_top ((Ideal.eq_top_iff_one _).mpr h), fun z hz => by simpa using hR z hz,
    W, ?_, fun f => ?_⟩
  · rw [OneMemClass.coe_one, one_smul]; exact hW
  · rw [map_one, map_one, one_mul]; exact localizedDerivation_algebraMap _ W f

include hc heps in
theorem isCompletionExtension_add {θ₁ θ₂ : Derivation k E E} {D₁ D₂ : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)}
    (h₁ : IsCompletionExtension P cmp epsh θ₁ D₁) (h₂ : IsCompletionExtension P cmp epsh θ₂ D₂) : IsCompletionExtension P cmp epsh (θ₁ + θ₂) (D₁ + D₂) := by
  obtain ⟨s₁, hs₁, hR₁, W₁, hW₁, he₁⟩ := h₁
  obtain ⟨s₂, hs₂, hR₂, W₂, hW₂, he₂⟩ := h₂
  have hA₁ : ∀ z ∈ P.chart.R, ((s₁ : E) • θ₁) z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact hR₁ z hz
  have hA₂ : ∀ z ∈ P.chart.R, ((s₂ : E) • θ₂) z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact hR₂ z hz
  have e1 := isCompletionDerivationExtension_smul P s₂ hA₁ hW₁
  have e2 := isCompletionDerivationExtension_smul P s₁ hA₂ hW₂
  have hm1 : ∀ z ∈ P.chart.R, (((s₂ : P.chart.R) : E) • (((s₁ : P.chart.R) : E) • θ₁)) z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact P.chart.R.mul_mem s₂.2 (hA₁ z hz)
  have hm2 : ∀ z ∈ P.chart.R, (((s₁ : P.chart.R) : E) • (((s₂ : P.chart.R) : E) • θ₂)) z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact P.chart.R.mul_mem s₁.2 (hA₂ z hz)
  have e3 := isCompletionDerivationExtension_add P hm1 hm2 e1 e2
  refine ⟨s₁ * s₂, fun h => ((isPrime_ttI P.chart).mem_or_mem h).elim hs₁ hs₂, fun z hz => ?_, _,
    isCompletionDerivationExtension_congr (fun z _ => ?_) e3, fun f => ?_⟩
  · rw [Derivation.add_apply, mul_add, Subalgebra.coe_mul]
    have := P.chart.R.add_mem (hm1 z hz) (hm2 z hz)
    simp only [Derivation.smul_apply, smul_eq_mul] at this
    convert this using 1; ring
  · simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, Subalgebra.coe_mul]; ring
  · rw [Derivation.add_apply, Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul,
      smul_eq_mul]
    simp only [map_add, map_mul]
    linear_combination (toLocalizedCompletion P epsh (cmp s₂)) * he₁ f + (toLocalizedCompletion P epsh (cmp s₁)) * he₂ f

include hc heps in
theorem isCompletionExtension_smul {θ : Derivation k E E} {Dd : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)} (h : IsCompletionExtension P cmp epsh θ Dd)
    (a : chartLocalizationAtCentre P.chart) : IsCompletionExtension P cmp epsh ((a : E) • θ) (chartLocalizationToLocalizedCompletion cmp epsh heps a • Dd) := by
  obtain ⟨s, hs, hR, W, hW, he⟩ := h
  obtain ⟨x, y, hy, hxy⟩ := (mem_Rtt_iff_div P.chart a).1 a.2
  have hy0 : ((y : P.chart.R) : E) ≠ 0 := coe_ne_zero_of_not_mem_prime P.chart.R P.chart.epsKernel (isPrime_ttI P.chart) hy
  have hA : ∀ z ∈ P.chart.R, ((s : E) • θ) z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact hR z hz
  have e1 := isCompletionDerivationExtension_smul P x hA hW
  have hay : (a : E) * y = x := by rw [hxy]; field_simp
  refine ⟨s * y, fun h => ((isPrime_ttI P.chart).mem_or_mem h).elim hs hy, fun z hz => ?_, _,
    isCompletionDerivationExtension_congr (fun z _ => ?_) e1, fun f => ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul, Subalgebra.coe_mul, show (s : E) * y * (a * θ z) = x * (s * θ z) by
      rw [← hay]; ring]
    exact P.chart.R.mul_mem x.2 (hR z hz)
  · simp only [Derivation.smul_apply, smul_eq_mul, Subalgebra.coe_mul, ← hay]; ring
  ·
    have hφ : toLocalizedCompletion P epsh (cmp y) * chartLocalizationToLocalizedCompletion cmp epsh heps a = toLocalizedCompletion P epsh (cmp x) := by
      have hx : (⟨(y : E), chart_le_Rtt P.chart y.2⟩ : chartLocalizationAtCentre P.chart) * a = ⟨(x : E), chart_le_Rtt P.chart x.2⟩ :=
        Subtype.ext (by rw [Subalgebra.coe_mul, mul_comm]; exact hay)
      have := congrArg (chartLocalizationToLocalizedCompletion cmp epsh heps) hx
      rw [map_mul, chartLocalizationToLocalizedCompletion_algebraMap, chartLocalizationToLocalizedCompletion_algebraMap] at this
      exact this
    rw [Derivation.smul_apply, smul_eq_mul, Derivation.smul_apply, smul_eq_mul]
    simp only [map_mul]
    linear_combination (toLocalizedCompletion P epsh (cmp s) * Dd (toLocalizedCompletion P epsh f)) * hφ + toLocalizedCompletion P epsh (cmp x) * he f

end IsExtR

end Foliation.AllRanks.Local.Slicing
