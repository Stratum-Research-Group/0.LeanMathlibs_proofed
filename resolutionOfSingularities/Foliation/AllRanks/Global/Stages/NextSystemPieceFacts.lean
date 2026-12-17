import Foliation.AllRanks.Global.Stages.EtaleOffZLocal
import Foliation.AllRanks.Global.Stages.ZigzagAtNextStage
import Foliation.AllRanks.Global.Stages.KummerStepHolds
import Foliation.AllRanks.Global.Stages.RootsOfUnityStep
import Foliation.AllRanks.Global.Stages.StageDatumRestriction
import Foliation.AllRanks.Resolution.InvariantDropReduction
import Foliation.AllRanks.Resolution.StagesUnderBaseChange
import Foliation.AllRanks.Resolution.ChartOverLowerInvariant

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Global.Stages.NextSystem

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

section Inv

theorem isLieDatum_baseChange_ringEquiv {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (ε : M ≃+* M')
    (D' : Fin Δ.rank → IntDerivation M') (hc : Δ.CompatibleDerivations (ε : M →+* M') D') (hΔ : Δ.IsLieDatum) :
    (Δ.baseChange (ε : M →+* M') D').IsLieDatum := by
  obtain ⟨hN, hU, hL⟩ := hΔ
  have hact : ∀ (a : Fin Δ.rank → M) (f : M),
      (Δ.baseChange (ε : M →+* M') D').action (fun i => ε (a i)) (ε f) = ε (Δ.action a f) := by
    intro a f
    simp only [DerivationDatum.action, DerivationDatum.baseChange, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hc i f
    simp only [RingEquiv.coe_toRingHom] at this
    rw [this]
  have hbrk : ∀ a b : Fin Δ.rank → M, (Δ.baseChange (ε : M →+* M') D').bracket (fun i => ε (a i)) (fun i => ε (b i)) =
      fun k => ε (Δ.bracket a b k) := by
    intro a b
    funext k
    rw [DerivationDatum.bracket, hact a (b k), hact b (a k)]
    simp only [DerivationDatum.bracket, DerivationDatum.baseChange, map_sub, map_add, map_sum, map_mul, RingEquiv.coe_toRingHom]
  refine ⟨?_, ?_, ?_⟩
  · haveI := hN
    exact isNoetherianRing_of_ringEquiv M ε
  · intro n hn
    have := (hU n hn).map (ε : M →+* M')
    simpa using this
  · intro a b f
    obtain ⟨a0, rfl⟩ : ∃ a0 : Fin Δ.rank → M, a = fun i => ε (a0 i) := ⟨fun i => ε.symm (a i), by funext i; simp⟩
    obtain ⟨b0, rfl⟩ : ∃ b0 : Fin Δ.rank → M, b = fun i => ε (b0 i) := ⟨fun i => ε.symm (b i), by funext i; simp⟩
    obtain ⟨f0, rfl⟩ : ∃ f0 : M, f = ε f0 := ⟨ε.symm f, by simp⟩
    have e1 : (Δ.baseChange (ε : M →+* M') D').action
        ((Δ.baseChange (ε : M →+* M') D').bracket (fun i => ε (a0 i)) (fun i => ε (b0 i))) (ε f0) =
        ε (Δ.action (Δ.bracket a0 b0) f0) := by
      have := congrArg (fun x => (Δ.baseChange (ε : M →+* M') D').action x (ε f0)) (hbrk a0 b0)
      exact this.trans (hact _ f0)
    refine e1.trans ?_
    rw [hL, map_sub]
    congr 1
    · exact ((congrArg (fun x => (Δ.baseChange (ε : M →+* M') D').action (fun i => ε (a0 i)) x)
        (hact b0 f0)).trans (hact a0 _)).symm
    · exact ((congrArg (fun x => (Δ.baseChange (ε : M →+* M') D').action (fun i => ε (b0 i)) x)
        (hact a0 f0)).trans (hact b0 _)).symm

theorem inv_map_ringEquiv {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (Δ' : DerivationDatum M') (ε : M ≃+* M')
    (hr : Δ'.rank = Δ.rank) (hD : ∀ i f, Δ'.derivation (Fin.cast hr.symm i) (ε f) = ε (Δ.derivation i f))
    (hR : Δ'.ideal = Δ.ideal.map (ε : M →+* M')) (hΔ : Δ.IsLieDatum) (q' : Ideal M') (hq' : q'.IsPrime)
    (hRq : Δ.ideal ≤ q'.comap (ε : M →+* M')) :
    Δ'.invariantAt q' = Δ.invariantAt (q'.comap (ε : M →+* M')) := by
  obtain ⟨r', D'', c', R'⟩ := Δ'
  simp only at hr hD hR
  subst hr
  have hc : Δ.CompatibleDerivations (ε : M →+* M') D'' := fun i f => by simpa using hD i f
  have e1 := (StageComparison.invariantBaseChange Δ (ε : M →+* M') D'' (q'.comap (ε : M →+* M')) q' hΔ
    (isLieDatum_baseChange_ringEquiv Δ ε D'' hc hΔ) hc (Ideal.comap_isPrime _ _) hRq hq' rfl).2.1
  rw [← e1]
  apply SameActions.inv_eq
  · exact ⟨fun η => ⟨η, fun f => rfl⟩, fun η => ⟨η, fun f => rfl⟩⟩
  · exact hR

end Inv

section Charts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem le_awayE (B : Subalgebra k E) (g : E) : B ≤ awayE B g :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem le_rootChart (B : Subalgebra k E) (J : Set E) (ph s : E) : B ≤ rootChart B J ph s := by
  intro x hx
  have hS : x ∈ Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J) := Algebra.subset_adjoin (Or.inl hx)
  have hI : IsIntegral (Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J)) x := by
    have : x = algebraMap (Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J)) E ⟨x, hS⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  exact ⟨hI, IntermediateField.subset_adjoin k _ (Or.inl hx)⟩

theorem mem_normE_adjoin_range {M : Type*} [CommRing M] (π : M →+* E) (m : M) :
    π m ∈ normE (Algebra.adjoin k (Set.range π)) :=
  self_le_normE _ (Algebra.subset_adjoin ⟨m, rfl⟩)

theorem idealSet_comap_inclusion {A B : Subalgebra k E} (h : A ≤ B) (Q : Ideal B) :
    idealSet (Q.comap (Subalgebra.inclusion h)) = idealSet Q ∩ (A : Set E) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨Subalgebra.inclusion h y, hy, rfl⟩, y.2⟩
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    exact ⟨⟨y, hx⟩, by
      show Subalgebra.inclusion h ⟨y, hx⟩ ∈ Q
      have : Subalgebra.inclusion h ⟨y, hx⟩ = y := Subtype.ext rfl
      rw [this]; exact hy, rfl⟩

variable (K : IntermediateField k E)

theorem offZ_comap_of_le [IsAlgClosed k] [CharZero k] {X Yi : Model k K} {π : IdealSheaf k K}
    (hX : IsNormalVariety X) (hYX : ∀ R1 ∈ Yi, ∃ R2 ∈ X, Dominates R1 R2)
    (O C : Subalgebra k E) (hOC : O ≤ C)
    (hB1 : ∀ p : Ideal O, p.IsPrime → ∃ R ∈ Yi, LiesOverPoint K O p R)
    (Q : Ideal C) (hQ : Q.IsPrime) (hoff : PrimeOffZ K X π C Q) :
    PrimeOffZ K X π O (Q.comap (Subalgebra.inclusion hOC)) := by
  have hBase := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hp : (Q.comap (Subalgebra.inclusion hOC)).IsPrime := Ideal.comap_isPrime _ Q
  have hdomCO := locE_dominates_locE_comap hOC Q hQ
  have hCloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (locE C Q) := (hBase.spec_iff.1 ⟨Q, hQ, rfl⟩).1
  have hS'loc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (restrictK K (locE C Q)) := isLocalSubalgebra_restrictK K hCloc
  obtain ⟨R, hRX, hlo, hπ⟩ := hoff
  have hSR : Dominates (restrictK K (locE C Q)) R := dominates_restrictK K hlo
  have hsep : ∀ R1 ∈ Yi, Dominates (restrictK K (locE C Q)) R1 → Dominates R1 R := by
    intro R1 hR1 hd
    obtain ⟨R2, hR2, hd2⟩ := hYX R1 hR1
    have := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).dom_eq hX hRX hR2 hS'loc hSR (dominates_trans_field hd hd2)
    rw [this]; exact hd2
  obtain ⟨R1, hR1, hlo1⟩ := hB1 _ hp
  have hR1R : Dominates R1 R := hsep R1 hR1 (dominates_restrictK K (dominates_trans_subalgebraE hdomCO hlo1))
  exact ⟨R, hRX, dominates_trans_subalgebraE hlo1 (dominates_toE_of_dominates K hR1R), hπ⟩

end Charts

end Foliation.AllRanks.Global.Stages.NextSystem

end
