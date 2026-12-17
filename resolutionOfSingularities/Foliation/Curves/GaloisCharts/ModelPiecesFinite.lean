import Foliation.Curves.GaloisCharts.ModelPieceAtPoint

namespace Foliation.Curves.GaloisCharts

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels GlobalStep GaloisCharts

universe u

theorem existsFiniteEquationPieceCover : ExistsFiniteEquationPieceCover.{u} := by
  intro k K _ _ _ _ D hD sX AX sW AW m hS
  classical
  have hbase := subalgebraSpectrumProperties k
  have hWc := hS.2.2.1
  have hB : ∀ j, IsAffineChart (AW j) := isChart_of_isNormalModel hWc.1 hS.2.2.2.1
  let Tj : Fin sW → Set K := fun j =>
    {f | f ∈ AW j ∧ ∃ G l : K, IsDeltaEquationPiece k D AW AX m (awaySubalgebra k (AW j) f) G l}
  have hTsub : ∀ j, Tj j ⊆ AW j := fun j f hf => hf.1
  have hloc : ∀ j, ∀ R ∈ spec (AW j), ∃ f ∈ Tj j, IsUnitIn R f := by
    intro j R hR
    obtain ⟨f, hf, hu, G, l, hp⟩ := exists_piece_around_localRing D hD AX AW m hS j R hR
    exact ⟨f, ⟨hf, G, l, hp⟩, hu⟩
  have hqc : ∀ j, ∃ T' ⊆ Tj j, T'.Finite ∧
      ∀ R ∈ spec (AW j), (∃ f ∈ Tj j, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f :=
    fun j => hbase.qc (hB j) (hTsub j)
  choose T' hT'sub hT'fin hT'cov using hqc
  let I : Set (Fin sW × K) := ⋃ j, (fun f => (j, f)) '' T' j
  have hIfin : I.Finite := Set.finite_iUnion fun j => (hT'fin j).image _
  have hex : ∀ p ∈ I, ∃ G l : K, IsDeltaEquationPiece k D AW AX m (awaySubalgebra k (AW p.1) p.2) G l := by
    intro p hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hp
    obtain ⟨f, hf, rfl⟩ := hj
    exact (hT'sub j hf).2
  choose! Gf lf hGl using hex
  set F := hIfin.toFinset with hF
  let e := F.equivFin
  refine ⟨F.card, fun t => awaySubalgebra k (AW (e.symm t).1.1) (e.symm t).1.2, fun t => Gf (e.symm t).1,
    fun t => lf (e.symm t).1, ?_, ?_, ?_⟩
  · have hj0 : 0 < sW := hWc.1.1
    let j0 : Fin sW := ⟨0, hj0⟩
    have htop : (⊤ : Subalgebra k K) ∈ spec (AW j0) := hbase.top (hWc.1.2 j0).2
    obtain ⟨f, hf, -⟩ := hT'cov j0 ⊤ htop (hloc j0 ⊤ htop)
    exact Finset.card_pos.2 ⟨(j0, f), hIfin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨j0, f, hf, rfl⟩)⟩
  · intro t
    exact hGl _ (hIfin.mem_toFinset.1 (e.symm t).2)
  · intro O hO
    obtain ⟨j, hOj⟩ := (isLocalRingOfModel_iff_mem_spec AW O).1 hO
    obtain ⟨f, hfT, hfu⟩ := hT'cov j O hOj (hloc j O hOj)
    have hpI : (j, f) ∈ F := hIfin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨j, f, hfT, rfl⟩)
    refine ⟨e ⟨(j, f), hpI⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [isLocalRingOfPiece_iff_mem_spec', awaySubalgebra_eq_away]
    exact AwaySubalgebras.mem_spec_away_of_isUnitIn (hT'sub j hfT).1 hfu.2.1 hOj hfu

end Foliation.Curves.GaloisCharts
