import LargeCharacteristic.Stage.PhaseOneFinite
import LargeCharacteristic.Excellent.Stage.Points
import LargeCharacteristic.Excellent.Stage.FirstStep
import LargeCharacteristic.Excellent.Stage.PointRings
import LargeCharacteristic.Excellent.LocalOnSpec
import LargeCharacteristic.Excellent.Stage.PhaseOneA

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic.Excellent

variable {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  {U₀ : Set X} {II : X.IdealSheafData}

theorem phaseOne_point_values_in_cover (I : ExcStageInvariant k d) (hX : ExcellentHypotheses d X)
    [Fact (ExcellentFiniteTypeStable k)] (st : Stage X) (hst : st.IsPhaseOne U₀ II)
    (s : Finset X.affineOpens) (hs : ∀ x : X, ∃ U ∈ s, x ∈ (U : X.Opens)) (U : X.affineOpens)
    (q : Ideal (st.affine U).algebra) (hq : q.IsPrime) (hpt : (st.affine U).IsPoint q) :
    ∃ V ∈ s, ∃ (q' : Ideal (st.affine V).algebra) (hq' : q'.IsPrime), (st.affine V).IsPoint q' ∧
      Stage.pointIo I f st V q' hq' = Stage.pointIo I f st U q hq ∧
      Stage.pointEp I f st V q' hq' = Stage.pointEp I f st U q hq := by
  classical
  obtain ⟨x, hx⟩ := st.exists_mem_of_isPoint U q hpt
  obtain ⟨V, hV, hxV⟩ := hs x
  obtain ⟨q', hq', -, -, φ, hφ⟩ := st.exists_point_of_mem_inter f U V x x.2 hxV q hpt hx
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  let _ : Algebra k Γ(X, V) := (baseRingHom f V).toAlgebra
  have _ := hq
  have _ := hq'.1
  have hE := (eftLocal_of_isPoint f hX st (Or.inl hst) U q hpt).1
  obtain ⟨hmu, hinv, hideal, -⟩ := I.map_algEquiv _ _ φ hE
  refine ⟨V, hV, q', hq'.1, hq', ?_, ?_⟩
  · simp only [Stage.pointIo, ExcStageInvariant.io, hmu, hinv]
  · funext j
    simp only [Stage.pointEp]
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun ha => and_congr_right fun ha' => ?_
    rw [hideal a ha ha', ← hφ j, Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨y, hy, he⟩
      obtain rfl := φ.injective he
      exact hy
    · intro h
      exact ⟨_, h, rfl⟩

theorem phaseOne_affine_finite (I : ExcStageInvariant k d) (hX : ExcellentHypotheses d X)
    [Fact (ExcellentFiniteTypeStable k)] (st : Stage X) (hst : st.IsPhaseOne U₀ II) (U : X.affineOpens) :
    {v | ∃ (q : Ideal (st.affine U).algebra) (hq : q.IsPrime), (st.affine U).IsPoint q ∧
        Stage.pointIo I f st U q hq = v}.Finite ∧
      ∀ v, {e | ∃ (q : Ideal (st.affine U).algebra) (hq : q.IsPrime), (st.affine U).IsPoint q ∧
        Stage.pointIo I f st U q hq = v ∧ Stage.pointEp I f st U q hq = e}.Finite := by
  classical
  obtain ⟨hN, hR⟩ := isNoetherianRing_isReduced_of_resolutionHypotheses hX U
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  have : Fact (IsExcellentRing Γ(X, U)) := ⟨isExcellentRing_affineOpen hX.2.2.1 U⟩
  have _ : IsReduced (st.affine U).algebra := affineStage_algebra_isReduced _
  have hEFT : ∀ (q : Ideal (st.affine U).algebra) [q.IsPrime], (st.affine U).IsPoint q →
      ExcLocal k d (Localization.AtPrime q) := fun q _ hq =>
    (eftLocal_of_isPoint f hX st (Or.inl hst) U q hq).1
  have hfin := phaseOne_ioAt_finite I (st.affine U) (hst U).1 (hst U).2.1 hEFT ⊥
    isHomogeneousIdealOf_bot Ideal.isRadical_bot
  refine ⟨hfin.subset ?_, fun v => ?_⟩
  · rintro v ⟨q, hq, hpt, rfl⟩
    exact ⟨q, hq, hpt, bot_le, rfl⟩
  · refine (Set.Finite.pi (t := fun _ : Fin st.r =>
      (fun m : ℕ => (m : ℝ) / I.den (ofLex v).2) '' Set.Iic (I.den (ofLex v).2))
      fun _ => (Set.finite_Iic _).image _).subset ?_
    rintro e ⟨q, hq, hpt, hv, rfl⟩ j -
    have _ := hq
    obtain ⟨m, hm, hep⟩ := phaseOne_epAt_den I (st.affine U) (hst U).1 (hst U).2.2.2.2.1 q hpt
      (hEFT q hpt) j
    have hD : I.den (I.inv (Localization.AtPrime q)) = I.den (ofLex v).2 := by
      rw [← hv]
      rfl
    rw [hD] at hm hep
    exact ⟨m, hm, hep.symm⟩

theorem ioSet_finite (I : ExcStageInvariant k d) (hX : ExcellentHypotheses d X)
    [Fact (ExcellentFiniteTypeStable k)]
    (_h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseOne U₀ II) :
    (Stage.ioSet I f st).Finite ∧ ∀ v, (Stage.epSet I f st v).Finite := by
  have _ : CompactSpace X := hX.1
  obtain ⟨s, hs⟩ := exists_finset_affineOpens_cover X
  have key := phaseOne_point_values_in_cover f I hX st hst s hs
  constructor
  · refine (s.finite_toSet.biUnion fun V _ =>
      (phaseOne_affine_finite f I hX st hst V).1).subset ?_
    rintro v ⟨U, q, hq, hpt, rfl⟩
    obtain ⟨V, hV, q', hq', hpt', hio, -⟩ := key U q hq hpt
    exact Set.mem_biUnion hV ⟨q', hq', hpt', hio⟩
  · intro v
    refine (s.finite_toSet.biUnion fun V _ =>
      (phaseOne_affine_finite f I hX st hst V).2 v).subset ?_
    rintro e ⟨U, q, hq, hpt, hv, rfl⟩
    obtain ⟨V, hV, q', hq', hpt', hio, hep⟩ := key U q hq hpt
    exact Set.mem_biUnion hV ⟨q', hq', hpt', hio.trans hv, hep⟩

end LargeCharacteristic.Excellent

end
