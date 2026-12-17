import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TubeOpenness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TubeNeighborhood

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem one_not_mem_pullback_of_isCentredAt (hP : ValuativePointProperties k) (hM : ModelProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K} (hWm : F.IsBlowupModel W)
    {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) {R : Subalgebra k K} (hR : R ∈ W) (c : w.IsCentredAt R) :
    (1 : K) ∉ pullback F.X F.π R := by
  intro h1
  have hX := ((hM.var hWm).2.2.2.2.2 R).1 ⟨hR, h1⟩
  have h := ((hP.norm_ops (W := F.X) (I := F.π) (J := F.π) (w := w) F.var F.idl F.idl
    ⟨R, hX.1, c⟩).2.2.2.2.2.2 R hX.1 c).2 hX.2
  have hL := hw.2
  rw [h] at hL
  have : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this
  linarith

theorem toFun_le_idealNorm {W : PointSpace k K} {J : IdealSheaf k K} {w : LocalSeminorm k K} {R : Subalgebra k K} (hR : R ∈ W) (c : w.IsCentredAt R)
    (hJ : ∀ R', J R' ⊆ R') {g : K} (hg : g ∈ J R) : w.v g ≤ idealNorm W J w := by
  refine le_csSup ⟨1, ?_⟩ ⟨R, hR, c, g, hg, rfl⟩
  rintro t ⟨R', -, c', f, hf, rfl⟩
  exact (c'.2 f (hJ R' hf)).1

theorem toFun_prod (w : LocalSeminorm k K) {ι : Type*} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ w.R) :
    w.v (∏ i ∈ s, g i) = ∏ i ∈ s, w.v (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      w.mul _ (h a (Finset.mem_insert_self a s)) _ (prod_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem toFun_eq_zero_of_mem_spanIn (w : LocalSeminorm k K) {A : Subalgebra k K} (hA : A ≤ w.R) {T : Set K} (hT : T ⊆ A)
    (h : ∀ g ∈ T, w.v g = 0) {x : K} (hx : x ∈ spanIn A T) : w.v x = 0 := by
  have hx' : x ∈ Submodule.span A T := hx
  clear hx
  have key : x ∈ A ∧ w.v x = 0 := by
    induction hx' using Submodule.span_induction with
    | mem y hy => exact ⟨hT hy, h y hy⟩
    | zero => exact ⟨zero_mem _, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.toFun_zero w⟩
    | add y z _ _ hy hz =>
      refine ⟨add_mem hy.1 hz.1, le_antisymm ?_ (w.nonneg _)⟩
      have := w.add y (hA hy.1) z (hA hz.1)
      rw [hy.2, hz.2, max_self] at this
      exact this
    | smul a y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact ⟨mul_mem a.2 hy.1, by rw [w.mul _ (hA a.2) _ (hA hy.1), hy.2, mul_zero]⟩
  exact key.2

theorem exists_forall_le_exp_not_mem_of_isCompact {α : Type*} [TopologicalSpace α] {S C : Set α} (hS : IsCompact S) (hC : IsClosed C) {ι : Type*}
    (G : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ G, ContinuousOn (f i) S) (hpos : ∀ i ∈ G, ∀ x ∈ S, 0 ≤ f i x)
    (h0 : ∀ x ∈ S, (∀ i ∈ G, f i x = 0) → x ∉ C) :
    ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ x ∈ S, (∀ i ∈ G, f i x ≤ Real.exp (1 - (ν : ℝ))) → x ∉ C := by
  by_contra hcon
  push Not at hcon
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let t : ℕ → Set S := fun ν =>
    Subtype.val ⁻¹' C ∩ ⋂ i ∈ G, {x : S | f i x ≤ Real.exp (1 - (ν : ℝ))}
  have hmt : ∀ ν (x : S), x ∈ t ν ↔ (x : α) ∈ C ∧ ∀ i ∈ G, f i x ≤ Real.exp (1 - (ν : ℝ)) := by
    intro ν x
    simp [t]
  have hanti : Antitone t := by
    intro a b hab x hx
    rw [hmt] at hx ⊢
    refine ⟨hx.1, fun i hi => ?_⟩
    refine (hx.2 i hi).trans (Real.exp_le_exp.2 ?_)
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hne : ∀ ν, (t ν).Nonempty := by
    intro ν
    obtain ⟨ν', hν', x, hxS, hxf, hxC⟩ := hcon ν
    exact ⟨⟨x, hxS⟩, hanti hν' ((hmt _ _).2 ⟨hxC, hxf⟩)⟩
  have hcl : ∀ ν, IsClosed (t ν) := by
    intro ν
    refine (hC.preimage continuous_subtype_val).inter (isClosed_biInter fun i hi => ?_)
    exact isClosed_le (continuousOn_iff_continuous_domRestrict.1 (hf i hi)) continuous_const
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    hanti.directed_ge hne (fun ν => (hcl ν).isCompact) hcl
  simp only [Set.mem_iInter] at hx
  refine h0 x.1 x.2 (fun i hi => ?_) ((hmt 0 x).1 (hx 0)).1
  by_contra hne0
  have hp : 0 < f i x := lt_of_le_of_ne (hpos i hi x.1 x.2) (Ne.symm hne0)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 - Real.log (f i x))
  have h1 := ((hmt n x).1 (hx n)).2
  have h2 : Real.exp (1 - (n : ℝ)) < f i x := by
    rw [← Real.exp_log hp]
    exact Real.exp_lt_exp.2 (by linarith)
  linarith [h1 i hi]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TubeNeighborhood
