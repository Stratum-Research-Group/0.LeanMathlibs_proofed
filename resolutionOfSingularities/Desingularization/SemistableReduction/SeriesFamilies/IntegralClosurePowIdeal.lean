import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.NormalizedBlowupValuationDomination
import Desingularization.SemistableReduction.SeriesFamilies.ExpandEmbedding
namespace Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes MvPowerSeries
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

lemma principalIdeal_pow (μ : K) (M : ℕ) : principalIdeal (k := k) (μ ^ M) = powIdeal (principalIdeal μ) M := by
  funext R
  show Desingularization.LogRegularModels.spanIn R {μ ^ M} = (((Submodule.span R (Desingularization.LogRegularModels.spanIn R {μ})) ^ M : Submodule R K) : Set K)
  unfold Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

lemma spanIn_pull_powIdeal_eq_powIdeal_pull (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R'' Rs O' : Subalgebra k K} (hR'' : R'' ∈ W) (hRs : IsLocalSubalgebra Rs) (hd : Desingularization.LogRegularModels.Dominates Rs R'')
    (hO' : IsLocalSubalgebra O') (hle : Rs ≤ O') (M : ℕ) :
    Desingularization.LogRegularModels.spanIn O' (Desingularization.LogRegularModels.pullback W (powIdeal J M) Rs) = powIdeal (Desingularization.LogRegularModels.pullback W J) M O' := by
  rw [hI.pull_at hW hR'' hRs hd]
  show Desingularization.LogRegularModels.spanIn O' (Desingularization.LogRegularModels.spanIn Rs (((Submodule.span R'' (J R'')) ^ M : Submodule R'' K) : Set K)) =
    (((Submodule.span O' (Desingularization.LogRegularModels.pullback W J O')) ^ M : Submodule O' K) : Set K)
  rw [pull_eq_spanIn_stalk_of_le hB hV hI hW hJ hR'' hO' (hd.1.trans hle), spanIn_spanIn_of_le hle, Submodule.span_pow]
  unfold Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq, Submodule.span_pow]
  exact spanIn_spanIn_of_le (hd.1.trans hle)

lemma exists_mem_rel_of_forall₂ {α β : Type*} {P : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ P l l')
    {x : α} (hx : x ∈ l) : ∃ y ∈ l', P x y := by
  induction h with
  | nil => simp at hx
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨y, hy, hp⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem isIdeal_and_isStrictlyStable_integralClosure_pow (hN : NormalizedBlowupChartDescription k) (hChF : PresentationChainWordProperties k) (hSt : StableIdealSheafProperties k) (hCF : CubeProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K}
    (hc : IsOneVariableCube A B i μ N) (ha : A.IsStable a) (hb : A.IsStable b) (hs : A.IsStable (wallQuotientIdeal A N M a b)) (hΞ : B.IsStable Ξ) :
    Desingularization.LogRegularModels.IsCoherentIdeal B.space (mulIdeal (pullAlong i A.space (wallQuotientIdeal A N M a b)) (wallIdeal i A.space μ M a b)) ∧
    IsStrictlyStable B.c (Desingularization.LogRegularModels.normalizedBlowup B.space (mulIdeal (pullAlong i A.space (wallQuotientIdeal A N M a b)) (wallIdeal i A.space μ M a b)))
      (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.LogRegularModels.pullback B.space (powIdeal Ξ M))) := by
  have hXB : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  obtain ⟨-, -, -, hpull, -, hprI, -⟩ := hCF A B i Unit (fun _ => μ) (fun _ => N) hc
  have inv : ∀ {J}, B.IsStable J → IsStable B.c B.space J := fun h => ⟨h.1.1, h.1.2.1, h.2⟩
  have hEqvX : IsEquivariant B.c B.space := (hChF.eqv_of_inv_blowup B.c hXB B.F.inv (inv hΞ)).1
  have ops := fun {I J : Desingularization.LogRegularModels.IdealSheaf k B.K} => (hSt.ops B.c hXB B.F.inv hEqvX (I := I) (J := J)).1
  have iμ : IsStable B.c B.space (principalIdeal (μ ^ M)) := by
    rw [principalIdeal_pow]; exact (ops (inv (hprI ()).1) (inv (hprI ()).1)).2.2 M
  have iw : IsStable B.c B.space (wallIdeal i A.space μ M a b) :=
    (ops (ops iμ (inv (hpull b hb))).2.1 (inv (hpull a ha))).1
  have iJ : IsStable B.c B.space (mulIdeal (pullAlong i A.space (wallQuotientIdeal A N M a b)) (wallIdeal i A.space μ M a b)) :=
    (ops (inv (hpull _ hs)) iw).2.1
  have hNv := hN.var hXB iJ.1
  have hWv := hNv.1
  have hWi := hNv.2.2.2 B.F.G B.F.inv iJ.2.1
  have hEqvW := (hChF.eqv_of_inv_blowup B.c hXB B.F.inv iJ).2
  have iP : IsStable B.c B.space (powIdeal Ξ M) := (ops (inv hΞ) (inv hΞ)).2.2 M
  have iPW := (hSt.pullI B.c hXB B.F.inv hWv hWi hNv.2.1.1 hEqvW).1 iP
  exact ⟨iJ.1, (hSt.icl_rad B.c hWv hWi hEqvW iPW).1⟩

end Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers
