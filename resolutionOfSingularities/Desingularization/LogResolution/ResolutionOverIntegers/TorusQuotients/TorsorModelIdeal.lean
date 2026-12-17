import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.CubeDomination
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {j : ℕ} (F : EquivariantBoundaryVariety k K j) (Nn Dd : IdealSheaf k K) (n : ℕ)

def torsorModelIdeal : IdealSheaf k K := idealMul (torsorNumeratorIdeal F Nn Dd n) (torsorDenominatorIdeal Nn Dd)

variable {F Nn Dd}

theorem isAdmissibleIdeal_torsorIdeals (hv : VarietyProperties k) (hM : ModelProperties k) (hNn : F.IsAdmissibleIdeal F.X Nn) (hDd : F.IsAdmissibleIdeal F.X Dd) :
    F.IsAdmissibleIdeal F.X (torsorNumeratorIdeal F Nn Dd n) ∧ F.IsAdmissibleIdeal F.X (torsorDenominatorIdeal Nn Dd) ∧ F.IsAdmissibleIdeal F.X (torsorModelIdeal F Nn Dd n) := by
  have hW := (hM.self F).1
  have hO := NumeratorDenominatorIdeals.isOpenSubspace_self hv F.var
  have hπ := (hM.self F).2
  have hp : F.IsAdmissibleIdeal F.X (idealPow F.π n) := (hM.qops hW hO hπ hπ).2.2.1 n
  have hm : F.IsAdmissibleIdeal F.X (idealMul (idealPow F.π n) Dd) := (hM.qops hW hO hp hDd).1
  have hn : F.IsAdmissibleIdeal F.X (torsorNumeratorIdeal F Nn Dd n) := (hM.qops hW hO hNn hm).2.1
  have hd : F.IsAdmissibleIdeal F.X (torsorDenominatorIdeal Nn Dd) := (hM.qops hW hO hNn hDd).2.1
  exact ⟨hn, hd, (hM.qops hW hO hn hd).1⟩

theorem boundaryIdeal_subset (hv : VarietyProperties k) (hI : IdealSheafProperties k) : ∀ R ∈ F.X, F.π R ⊆ (R : Set K) :=
  fun R hR => (hI.at_pt (NumeratorDenominatorIdeals.isOpenSubspace_self hv F.var) F.idl hR).1

theorem isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal (hI : IdealSheafProperties k) {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) : IsCosupportedIn F.X J F.π := by
  intro R hR
  have := hJ.2.2 R hR
  rwa [hI.pull_self F.var F.idl hR] at this

theorem radicalIn_spanIn_singleton {R : Subalgebra k K} {a : K} : radicalIn R (spanIn R {a}) = radicalIn R {a} := by
  unfold radicalIn; rw [spanIn_spanIn_of_le le_rfl]

theorem mem_boundaryMonoid_of_spanIn_eq_singleton (hI : IdealSheafProperties k) {W : PointSpace k K} (hWo : IsOpenSubspace W W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) {a : K} (ha : J R = spanIn R {a})
    (hcos : pullback F.X F.π R ⊆ radicalIn R (J R)) : a ∈ boundaryMonoid (pullback F.X F.π) R := by
  obtain ⟨hsub, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt hWo hJ hR
  have haJ : a ∈ J R := by rw [ha]; exact subset_spanIn rfl
  refine ⟨hsub haJ, ?_, ?_⟩
  · intro h0
    have hfJ : f ∈ J R := by rw [hT]; exact subset_spanIn hfT
    rw [ha, h0] at hfJ
    obtain ⟨c, -, hc⟩ := exists_mul_of_mem_spanIn_singleton hfJ
    exact hf0 (by rw [hc, mul_zero])
  · rw [ha, radicalIn_spanIn_singleton] at hcos; exact hcos

variable (F Nn Dd)

theorem radiusTorsorHypotheses_normalizedBlowup_torsorModelIdeal (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hM : ModelProperties k)
    (hNn : F.IsAdmissibleIdeal F.X Nn) (hDd : F.IsAdmissibleIdeal F.X Dd) {r : ℕ} (hr : 0 < r)
    (hne : (normalizedBlowup F.X (torsorModelIdeal F Nn Dd n)).Nonempty) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F (normalizedBlowup F.X (torsorModelIdeal F Nn Dd n)) (normalizedBlowup F.X (torsorModelIdeal F Nn Dd n)) (pullback F.X (torsorNumeratorIdeal F Nn Dd n)) (pullback F.X (torsorDenominatorIdeal Nn Dd)) r := by
  obtain ⟨hn, hd, hJ⟩ := isAdmissibleIdeal_torsorIdeals n hv hM hNn hDd
  have hWm : F.IsBlowupModel (normalizedBlowup F.X (torsorModelIdeal F Nn Dd n)) := ⟨_, hJ, rfl⟩
  obtain ⟨hWv, hWinv, -⟩ := hM.var hWm
  have hWo := NumeratorDenominatorIdeals.isOpenSubspace_self hv hWv
  have hov : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup F.X (torsorModelIdeal F Nn Dd n)) F.X := normalizedBlowup_liesOver
  have pn := hI.pull_idl F.var hWo hov hn.1
  have pd := hI.pull_idl F.var hWo hov hd.1
  have pJ := hI.pull_idl F.var hWo hov hJ.1
  have hcn := pn.2.1 F.π (isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal hI hn)
  have hcd := pd.2.1 F.π (isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal hI hd)
  refine ⟨hWm, hWo, hne, hWinv, hr, pn.1, pd.1, pn.2.2 F.G F.inv hWinv hn.2.1, pd.2.2 F.G F.inv hWinv hd.2.1,
    fun R _ => pullback_mono (torsorNumeratorIdeal_subset_torsorDenominatorIdeal (boundaryIdeal_subset hv hI) n) R, fun R hR => ?_⟩
  have hl : IsLocalSubalgebra R := (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hWv hR).1
  obtain ⟨R₀, hR₀, hdR⟩ := hov R hR
  obtain ⟨g, hg⟩ := (hN.var F.var hJ.1).2.2.1 R hR
  rw [torsorModelIdeal, (hI.pull_ops F.var hl ⟨R₀, hR₀, hdR⟩).1] at hg
  have hg0 : g ≠ 0 := by
    obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt hWo pJ.1 hR
    intro h0
    have hfJ : f ∈ pullback F.X (torsorModelIdeal F Nn Dd n) R := by rw [hT]; exact subset_spanIn hfT
    rw [torsorModelIdeal, (hI.pull_ops F.var hl ⟨R₀, hR₀, hdR⟩).1, hg, h0] at hfJ
    obtain ⟨c, -, hc⟩ := exists_mul_of_mem_spanIn_singleton hfJ
    exact hf0 (by rw [hc, mul_zero])
  have hg' : spanIn R {f | ∃ a ∈ pullback F.X (torsorNumeratorIdeal F Nn Dd n) R, ∃ b ∈ pullback F.X (torsorDenominatorIdeal Nn Dd) R, f = a * b} =
      spanIn R {g} := hg
  have hg'' : spanIn R {f | ∃ a ∈ pullback F.X (torsorDenominatorIdeal Nn Dd) R, ∃ b ∈ pullback F.X (torsorNumeratorIdeal F Nn Dd n) R, f = a * b} =
      spanIn R {g} := by
    rw [← hg']; congr 1; ext f
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, mul_comm _ _⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, mul_comm _ _⟩
  obtain ⟨a₁, ha₁⟩ := exists_spanIn_singleton_of_spanIn_mul_eq_singleton hb hl (hI.at_pt hWo pn.1 hR).2.1 hg0 hg'
  obtain ⟨a₂, ha₂⟩ := exists_spanIn_singleton_of_spanIn_mul_eq_singleton hb hl (hI.at_pt hWo pd.1 hR).2.1 hg0 hg''
  exact ⟨⟨a₁, mem_boundaryMonoid_of_spanIn_eq_singleton hI hWo pn.1 hR ha₁ (hcn R hR), ha₁⟩, ⟨a₂, mem_boundaryMonoid_of_spanIn_eq_singleton hI hWo pd.1 hR ha₂ (hcd R hR), ha₂⟩⟩

theorem idealMul_pullback_subset_pullback_torsorNumeratorIdeal (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k)
    (hNn : F.IsAdmissibleIdeal F.X Nn) (hDd : F.IsAdmissibleIdeal F.X Dd) :
    ∀ R ∈ normalizedBlowup F.X (torsorModelIdeal F Nn Dd n), idealMul (idealPow (pullback F.X F.π) n) (pullback F.X (torsorDenominatorIdeal Nn Dd)) R ⊆
      pullback F.X (torsorNumeratorIdeal F Nn Dd n) R := by
  intro R hR
  obtain ⟨-, -, hJ⟩ := isAdmissibleIdeal_torsorIdeals n hv hM hNn hDd
  have hWm : F.IsBlowupModel (normalizedBlowup F.X (torsorModelIdeal F Nn Dd n)) := ⟨_, hJ, rfl⟩
  have hWv := (hM.var hWm).1
  have hl : IsLocalSubalgebra R := (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hWv hR).1
  obtain ⟨R₀, hR₀, hdR⟩ := (normalizedBlowup_liesOver : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup F.X (torsorModelIdeal F Nn Dd n)) F.X) R hR
  have hops := hI.pull_ops (I := idealPow F.π n) (J := torsorDenominatorIdeal Nn Dd) F.var hl ⟨R₀, hR₀, hdR⟩
  have e : idealMul (idealPow (pullback F.X F.π) n) (pullback F.X (torsorDenominatorIdeal Nn Dd)) R = pullback F.X (idealMul (idealPow F.π n) (torsorDenominatorIdeal Nn Dd)) R := by
    rw [hops.1]
    have hp := (hI.pull_ops (I := F.π) (J := F.π) F.var hl ⟨R₀, hR₀, hdR⟩).2.2 n
    unfold idealMul; rw [hp]
  rw [e]
  exact pullback_mono (idealMul_idealPow_subset_torsorNumeratorIdeal (boundaryIdeal_subset hv hI) n) R
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
