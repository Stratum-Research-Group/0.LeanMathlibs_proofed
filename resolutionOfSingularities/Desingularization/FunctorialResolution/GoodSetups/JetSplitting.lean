import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.SplittingOfSubmodules
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJets.AdaptedJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusBases
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
namespace Desingularization.FunctorialResolution.GoodSetups.JetSplitting
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.exists_split_jet : _root_.Desingularization.FunctorialResolution.GoodSetups.JetsSplitByWeight := by
  intro k _ _ p _ _ A K _ _ _ _ _ Q e m n₁ hP hM hm ι N hN
  classical
  have hnoeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (n₁ + 1) ×ˢ Finset.range (n₁ + 1)).filter (fun ν => ν.1 + ν.2 ≤ n₁)
  have hS : ∀ ν : ℕ × ℕ, ν.1 + ν.2 ≤ n₁ → ν ∈ S := by
    intro ν h
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hS' : ∀ ν ∈ S, ν.1 + ν.2 ≤ n₁ := by
    intro ν h
    simp only [S, Finset.mem_filter] at h
    exact h.2
  choose sν hsν using fun ν => _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.exists_finset_decomposition N (Q.piece ν) (hM ν) (hN.2 ν)
  have hfg : ∀ t : (ℕ × ℕ) × ι, (Q.piece t.1 ⊓ N t.2).FG := fun t =>
    (isNoetherian_submodule.mp (isNoetherian_of_fg_of_noetherian _ (hM t.1))) _ inf_le_left
  let S2 : Finset ((ℕ × ℕ) × ι) := S.biUnion fun ν => (sν ν).image fun a => (ν, a)
  obtain ⟨y, hy, hAy⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.exists_frobeniusBasisMod k p Q.baseIdeal e m hP hm (fun t => Q.piece t.1 ⊓ N t.2) hfg S2
  have hAν : ∀ ν ∈ S, ∃ (r : ℕ) (b : Fin r → K), _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IsFrobeniusBasisAfterInverting Q y m (p ^ e) ν b ∧ ∀ i, ∃ a, b i ∈ N a := by
    intro ν hν
    have h1 : ∀ a : sν ν, ∃ (r : ℕ) (b : Fin r → K), _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.IsFrobeniusBasisMod Q.baseIdeal y m (p ^ e) (Q.piece ν ⊓ N a) b :=
      fun a => hAy (ν, a) (Finset.mem_biUnion.mpr ⟨ν, hν, Finset.mem_image_of_mem _ a.2⟩)
    choose r b hb using h1
    have hc := _root_.Desingularization.FunctorialResolution.GoodSetups.FrobeniusBases.isFrobeniusBasisMod_sigma hN.1 Q.baseIdeal (Q.piece ν) (sν ν) (hsν ν) y m (p ^ e) r b hb
    let eqv := Fintype.equivFin (Σ a : sν ν, Fin (r a))
    exact ⟨_, fun i => b (eqv.symm i).1 (eqv.symm i).2, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.isFrobeniusBasisAfterInverting_reindex Q y m (p ^ e) ν eqv.symm _ hc,
      fun i => ⟨(eqv.symm i).1, (Submodule.mem_inf.mp ((hb _).1 _)).2⟩⟩
  refine ⟨y, hy, ?_⟩
  let _ : Algebra (Localization.Away y) (Localization.Away (algebraMap A K y)) :=
    (Localization.awayMap (algebraMap A K) y).toAlgebra
  intro Q' hIS hMν κ' hκ'
  have hc : ∀ a : A, algebraMap (Localization.Away y) (Localization.Away (algebraMap A K y))
      (algebraMap A (Localization.Away y) a) =
      algebraMap K (Localization.Away (algebraMap A K y)) (algebraMap A K a) := by
    intro a
    rw [RingHom.algebraMap_toAlgebra]
    exact IsLocalization.map_eq _ _
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  choose! r b hb hbN using hAν
  let I : Finset ((ℕ × ℕ) × ℕ) := (S ×ˢ Finset.range (S.sup r)).filter (fun x => x.2 < r x.1)
  have hI : ∀ x, x ∈ I ↔ x.1 ∈ S ∧ x.2 < r x.1 := by
    intro x
    simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, lt_of_lt_of_le h2 (Finset.le_sup h1)⟩, h2⟩
  let E : Fin I.card ≃ I := I.equivFin.symm
  let bb : ℕ × ℕ → ℕ → K := fun ν j => if h : j < r ν then b ν ⟨j, h⟩ else 0
  have hbb : ∀ ν ν' j (h : ν' = ν) (hj : j < r ν), bb ν' j = b ν ⟨j, hj⟩ := by
    rintro ν ν' j rfl hj
    simp only [bb, dif_pos hj]
  let deg : Fin I.card → ℕ × ℕ := fun i => (E i).1.1
  let w : Fin I.card → Localization.Away (algebraMap A K y) :=
    fun i => algebraMap K _ (bb (E i).1.1 (E i).1.2)
  have hmemI : ∀ i, (E i).1.1 ∈ S ∧ (E i).1.2 < r (E i).1.1 := fun i => (hI _).mp (E i).2
  have hdeg : ∀ i, (deg i).1 + (deg i).2 ≤ n₁ := fun i => hS' _ (hmemI i).1
  have hfib : ∀ ν ∈ S, ∃ eq : {i // deg i = ν} ≃ Fin (r ν), ∀ i, w i.1 = algebraMap K _ (b ν (eq i)) := by
    intro ν hν
    have hlt : ∀ i : {i // deg i = ν}, (E i.1).1.2 < r ν := by
      intro i
      have h := (hmemI i.1).2
      rw [show (E i.1).1.1 = ν from i.2] at h
      exact h
    refine ⟨{ toFun := fun i => ⟨(E i.1).1.2, hlt i⟩
              invFun := fun j => ⟨E.symm ⟨(ν, j.1), (hI _).mpr ⟨hν, j.2⟩⟩, by simp [deg]⟩
              left_inv := ?_
              right_inv := ?_ }, ?_⟩
    · rintro ⟨i, hi⟩
      refine Subtype.ext (E.symm_apply_eq.mpr (Subtype.ext ?_))
      exact Prod.ext hi.symm rfl
    · intro j
      simp
    · intro i
      show algebraMap K _ (bb (E i.1).1.1 (E i.1).1.2) = algebraMap K _ (b ν ⟨(E i.1).1.2, hlt i⟩)
      rw [hbb ν _ _ i.2 (hlt i)]
  have hw : ∀ i, w i ∈ Q'.piece (deg i) := by
    intro i
    rw [hMν]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    rw [hbb _ _ _ rfl (hmemI i).2]
    exact (hb _ (hmemI i).1).1 _
  have hco : ∀ ν : ℕ × ℕ, ν.1 + ν.2 ≤ n₁ → ∀ x ∈ Q'.piece ν, ∃! c : {i // deg i = ν} → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q'.baseIdeal (p ^ e),
      x - ∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ' (c i)) • w i.1 ∈ Q'.baseIdeal ^ m • Q'.piece ν := by
    intro ν hν
    obtain ⟨eq, heq⟩ := hfib ν (hS ν hν)
    have hA := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.isFrobeniusBasisAfterInverting_reindex Q y m (p ^ e) ν eq (b ν) (hb ν (hS ν hν))
    obtain ⟨t1, t2, t3⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.isFrobeniusBasisAfterInverting_of_map hc Q hP hy m (p ^ e) hq Q' hIS ν (hMν ν) _ hA
    exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.frobenius_coordinates k p Q' e m κ' hκ' ν (fun i : {i // deg i = ν} => w i.1) (by simp_rw [heq]; exact t1)
      (by simp_rw [heq]; exact t2) (by simp_rw [heq]; exact t3)
  obtain ⟨J, w', hJn, hJ, f, hf⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJets.exists_jet_of_unique_coordinates Q' (p ^ e) m n₁ I.card κ' deg w hdeg hw hco
  refine ⟨J, w', fun i => (hbN _ (hmemI (f i)).1 ⟨_, (hmemI (f i)).2⟩).choose, hJn, hJ, fun i => ?_⟩
  refine ⟨_, (hbN _ (hmemI (f i)).1 ⟨_, (hmemI (f i)).2⟩).choose_spec, ?_⟩
  rw [hf i]
  show algebraMap K _ (bb (E (f i)).1.1 (E (f i)).1.2) = _
  rw [hbb _ _ _ rfl (hmemI (f i)).2]

end

end Desingularization.FunctorialResolution.GoodSetups.JetSplitting
