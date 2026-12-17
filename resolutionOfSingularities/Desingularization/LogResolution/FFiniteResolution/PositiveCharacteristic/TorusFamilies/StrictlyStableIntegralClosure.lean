import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalizedBlowupPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusExpansions
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending MvPowerSeries
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

lemma principalIdeal_pow (μ : K) (M : ℕ) : principalIdeal (k := k) (μ ^ M) = powIdeal (principalIdeal μ) M := by
  funext R
  show spanIn R {μ ^ M} = (((Submodule.span R (spanIn R {μ})) ^ M : Submodule R K) : Set K)
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

lemma spanIn_pullback_powIdeal_eq (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} (hW : IsNormalSeparatedVariety W)
    (hJ : IsCoherentIdeal W J) {R'' Rs O' : Subalgebra k K} (hR'' : R'' ∈ W) (hRs : IsLocalSubalgebra Rs) (hd : Dominates Rs R'')
    (hO' : IsLocalSubalgebra O') (hle : Rs ≤ O') (M : ℕ) :
    spanIn O' (pullback W (powIdeal J M) Rs) = powIdeal (pullback W J) M O' := by
  rw [hI.pull_at hW hR'' hRs hd]
  show spanIn O' (spanIn Rs (((Submodule.span R'' (J R'')) ^ M : Submodule R'' K) : Set K)) =
    (((Submodule.span O' (pullback W J O')) ^ M : Submodule O' K) : Set K)
  rw [pullback_eq_spanIn_stalk hB hV hI hW hJ hR'' hO' (hd.1.trans hle), spanIn_spanIn_eq hle, Submodule.span_pow]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow]
  exact spanIn_spanIn_eq (hd.1.trans hle)

lemma exists_mem_of_forall₂ {α β : Type*} {P : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ P l l')
    {x : α} (hx : x ∈ l) : ∃ y ∈ l', P x y := by
  induction h with
  | nil => simp at hx
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨y, hy, hp⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStrictlyStable_integralClosureIdeal_pullback_powIdeal (hN : NormalizedBlowupProperties k) (hChF : ChainProperties k) (hSt : StabilityProperties k) (hCF : CubeProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K}
    (hc : IsCubeOneVariable A B i μ N) (ha : A.IsStable a) (hb : A.IsStable b) (hs : A.IsStable (quotientCenterIdeal A N M a b)) (hΞ : B.IsStable Ξ) :
    IsCoherentIdeal B.space (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b)) ∧
    IsStrictlyStable B.c (normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b)))
      (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (pullback B.space (powIdeal Ξ M))) := by
  have hXB : IsNormalSeparatedVariety B.space := B.F.var
  obtain ⟨-, -, -, hpull, -, hprI, -⟩ := hCF A B i Unit (fun _ => μ) (fun _ => N) hc
  have inv : ∀ {J}, B.IsStable J → IsStable B.c B.space J := fun h => ⟨h.1.1, h.1.2.1, h.2⟩
  have hEqvX : IsEquivariant B.c B.space := (hChF.isEquivariant_and_blowup_of_isStable B.c hXB B.F.inv (inv hΞ)).1
  have ops := fun {I J : IdealSheaf k B.K} => (hSt.ops B.c hXB B.F.inv hEqvX (I := I) (J := J)).1
  have iμ : IsStable B.c B.space (principalIdeal (μ ^ M)) := by
    rw [principalIdeal_pow]; exact (ops (inv (hprI ()).1) (inv (hprI ()).1)).2.2 M
  have iw : IsStable B.c B.space (wallIdeal i A.space μ M a b) :=
    (ops (ops iμ (inv (hpull b hb))).2.1 (inv (hpull a ha))).1
  have iJ : IsStable B.c B.space (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b)) :=
    (ops (inv (hpull _ hs)) iw).2.1
  have hNv := hN.var hXB iJ.1
  have hWv := hNv.1
  have hWi := hNv.2.2.2 B.F.G B.F.inv iJ.2.1
  have hEqvW := (hChF.isEquivariant_and_blowup_of_isStable B.c hXB B.F.inv iJ).2
  have iP : IsStable B.c B.space (powIdeal Ξ M) := (ops (inv hΞ) (inv hΞ)).2.2 M
  have iPW := (hSt.pullI B.c hXB B.F.inv hWv hWi hNv.2.1.1 hEqvW).1 iP
  exact ⟨iJ.1, (hSt.icl_rad B.c hWv hWi hEqvW iPW).1⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure
