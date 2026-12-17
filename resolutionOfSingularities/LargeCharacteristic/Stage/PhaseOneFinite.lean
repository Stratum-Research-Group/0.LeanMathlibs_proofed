import LargeCharacteristic.Stage.PhaseOneA
import LargeCharacteristic.Stage.Localisation
import LargeCharacteristic.Stage.Hypotheses
import LargeCharacteristic.Stage.PointRings
import LargeCharacteristic.Stage.FirstStep
import LargeCharacteristic.Stage.LaurentReduced

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic

theorem exists_finset_affineOpens_cover (X : Scheme.{u}) [CompactSpace X] :
    ∃ s : Finset X.affineOpens, ∀ x : X, ∃ U ∈ s, x ∈ (U : X.Opens) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens => ((U : X.Opens) : Set X))
    (fun U => (U : X.Opens).isOpen) (fun x _ => by
      obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
      exact Set.mem_iUnion.2 ⟨⟨W, hW⟩, hxW⟩)
  refine ⟨s, fun x => ?_⟩
  obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  exact ⟨U, hU, hx⟩

variable {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  {U₀ : Set X} {II : X.IdealSheafData} {p : ℕ}

theorem phaseOne_point_values_in_cover (I : StageInvariant k d) (hX : ResolutionHypotheses d f)
    [Fact p.Prime] [CharP k p] (st : Stage X) (hst : st.IsPhaseOne U₀ II)
    (s : Finset X.affineOpens) (hs : ∀ x : X, ∃ U ∈ s, x ∈ (U : X.Opens)) (U : X.affineOpens)
    (q : Ideal (st.affine U).algebra) (hq : q.IsPrime) (hpt : (st.affine U).IsPoint q) :
    ∃ V ∈ s, ∃ (q' : Ideal (st.affine V).algebra) (hq' : q'.IsPrime), (st.affine V).IsPoint q' ∧
      st.pointIo I f V q' hq' = st.pointIo I f U q hq ∧
      st.pointEp I f V q' hq' = st.pointEp I f U q hq := by
  classical
  obtain ⟨x, hx⟩ := st.exists_mem_of_isPoint U q hpt
  obtain ⟨V, hV, hxV⟩ := hs x
  obtain ⟨q', hq', -, -, φ, hφ⟩ := st.exists_point_of_mem_inter f U V x x.2 hxV q hpt hx
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  let _ : Algebra k Γ(X, V) := (baseRingHom f V).toAlgebra
  have _ := hq
  have _ := hq'.1
  have hE := (eftLocal_of_isPoint (p := p) f hX st (Or.inl hst) U q hpt).1
  obtain ⟨hmu, hinv, hideal, -⟩ := I.map_algEquiv _ _ φ hE
  refine ⟨V, hV, q', hq'.1, hq', ?_, ?_⟩
  · simp only [Stage.pointIo, StageInvariant.io, hmu, hinv]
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

theorem affineStage_algebra_isReduced {R : Type*} [CommRing R] [IsReduced R] {r : ℕ}
    (st : AffineStage R r) : IsReduced st.algebra := by
  exact laurentReduced_algebra_isReduced st

theorem isHomogeneousIdealOf_bot {R : Type*} [CommRing R] {r : ℕ}
    {S : Subalgebra R (Laurent R r)} : IsHomogeneousIdealOf (⊥ : Ideal S) := by
  intro x hx l h
  rw [Ideal.mem_bot] at hx ⊢
  subst hx
  apply Subtype.ext
  simp [Laurent.component, Laurent.monomial]

theorem phaseOne_affine_finite (I : StageInvariant k d) (hX : ResolutionHypotheses d f)
    [Fact p.Prime] [CharP k p] (st : Stage X) (hst : st.IsPhaseOne U₀ II) (U : X.affineOpens) :
    {v | ∃ (q : Ideal (st.affine U).algebra) (hq : q.IsPrime), (st.affine U).IsPoint q ∧
        st.pointIo I f U q hq = v}.Finite ∧
      ∀ v, {e | ∃ (q : Ideal (st.affine U).algebra) (hq : q.IsPrime), (st.affine U).IsPoint q ∧
        st.pointIo I f U q hq = v ∧ st.pointEp I f U q hq = e}.Finite := by
  classical
  obtain ⟨hN, hR⟩ := isNoetherianRing_isReduced_of_resolutionHypotheses f hX U
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  have _ : Algebra.FiniteType k Γ(X, U) := finiteType_affineOpen f hX.2.2.1 U
  have _ : IsReduced (st.affine U).algebra := affineStage_algebra_isReduced _
  have hEFT : ∀ (q : Ideal (st.affine U).algebra) [q.IsPrime], (st.affine U).IsPoint q →
      EFTLocal k d (Localization.AtPrime q) := fun q _ hq =>
    (eftLocal_of_isPoint (p := p) f hX st (Or.inl hst) U q hq).1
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

theorem ioSet_finite (I : StageInvariant k d) (hX : ResolutionHypotheses d f) [Fact p.Prime] [CharP k p]
    (_h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseOne U₀ II) :
    (st.ioSet I f).Finite ∧ ∀ v, (st.epSet I f v).Finite := by
  have _ : QuasiCompact f := hX.2.2.2.1
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨s, hs⟩ := exists_finset_affineOpens_cover X
  have key := phaseOne_point_values_in_cover (p := p) f I hX st hst s hs
  constructor
  · refine (s.finite_toSet.biUnion fun V _ =>
      (phaseOne_affine_finite (p := p) f I hX st hst V).1).subset ?_
    rintro v ⟨U, q, hq, hpt, rfl⟩
    obtain ⟨V, hV, q', hq', hpt', hio, -⟩ := key U q hq hpt
    exact Set.mem_biUnion hV ⟨q', hq', hpt', hio⟩
  · intro v
    refine (s.finite_toSet.biUnion fun V _ =>
      (phaseOne_affine_finite (p := p) f I hX st hst V).2 v).subset ?_
    rintro e ⟨U, q, hq, hpt, hv, rfl⟩
    obtain ⟨V, hV, q', hq', hpt', hio, hep⟩ := key U q hq hpt
    exact Set.mem_biUnion hV ⟨q', hq', hpt', hio.trans hv, hep⟩

end LargeCharacteristic

end
