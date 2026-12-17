import Desingularization.SemistableReduction.SeriesFamilies.CubeGaussExtension
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeRestrictionDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.CubeGaussExtension
universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeGaussExtension_of_gaussNormProperties (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hP : SeminormPointProperties k) (hM : NormalizedBlowupModelProperties k) (hG : GaussNormProperties k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGaussExtension k := by
  intro A B i ι _ v N hC w hw r hrq
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.F.X := A.F.var
  obtain ⟨hwX, hw1, R, hRX, hcen⟩ := hw
  have hv := hC.indep
  have hv0 : ∀ a, v a ≠ 0 := fun a => hv.ne_zero a
  have hopen : Desingularization.LogRegularModels.IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  have hnm : 0 < A.idealNorm A.F.π w :=
    hM.pos (hM.self A.F).1 hopen A.F.idl (hM.self A.F).2.2.2 ⟨hwX, hw1, R, hRX, hcen⟩
  have hrpos : ∀ a, 0 < r a := fun a => lt_of_lt_of_le (pow_pos hnm _) (hrq a).1
  have hpow : ∀ n, ∀ f ∈ powIdeal A.F.π n R, w.v f ≤ A.idealNorm A.F.π w ^ n := by
    intro n f hf
    have hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.F.X (powIdeal A.F.π n) := (hI.ops A.F.idl A.F.idl).2.2.1 n
    obtain ⟨-, -, T, hTf, ⟨t, htT, -⟩, hJT⟩ := hI.at_pt hopen hJ hRX
    have hTR : T ⊆ R := fun t ht => (hI.at_pt hopen hJ hRX).1 (by rw [hJT]; exact Submodule.subset_span ht)
    have h1 := (hP.norm hX hRX hcen hTf ⟨t, htT⟩ hTR hJT).2 f hf
    have h2 := (hP.norm_ops hX A.F.idl A.F.idl ⟨R, hRX, hcen⟩).2.2.1 n
    exact h1.trans (le_of_eq h2)
  have hRw : R ≤ w.R := hcen.1
  have hsubR : A.F.π R ⊆ R := ideal_apply_subset hB hV hX A.F.idl hRX
  have hsubW : A.F.π w.R ⊆ w.R := ideal_apply_subset hB hV hX A.F.idl hwX
  set D : Subalgebra k B.K := Algebra.adjoin k ((R.map i : Set B.K) ∪ Set.range v ∪
    ⋃ a, (fun f => i f / v a) '' powIdeal A.F.π (N a) R) with hDdef
  have hgen3 : ∀ a, ∀ f ∈ powIdeal A.F.π (N a) R, i f / v a ∈ D := fun a f hf =>
    Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨a, f, hf, rfl⟩))
  have hgen1 : ∀ f ∈ R, i f ∈ D := fun f hf => Algebra.subset_adjoin (Or.inl (Or.inl ((apply_mem_map_iff i R f).2 hf)))
  have hgen2 : ∀ a, v a ∈ D := fun a => Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))
  have hDE : D ≤ laurentRingAway i w.R v := by
    apply Algebra.adjoin_le
    rintro x ((hx | ⟨a, rfl⟩) | hx)
    · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx
      exact algHom_mem_laurentRingAway i w.R v (hRw hf)
    · exact var_mem_laurentRingAway i w.R v a
    · obtain ⟨a, f, hf, rfl⟩ := Set.mem_iUnion.1 hx
      show i f / v a ∈ _
      rw [div_eq_mul_inv]
      exact mul_mem (algHom_mem_laurentRingAway i w.R v (hRw (powIdeal_subset hsubR _ hf))) (inv_var_mem_laurentRingAway i w.R v hv0 a)
  have hDL : ∀ x ∈ D, MemLaurentRing i w v x := fun x hx => laurentRingAway_le_laurentSubalgebra i w v hv0 (hDE hx)
  have hvinv : ∀ a, gaussSeminorm i w v r (v a)⁻¹ = (r a)⁻¹ := by
    intro a
    have e := gaussSeminorm_mul hv hrpos (memLaurentRing_var (i := i) (w := w) a) (memLaurentRing_inv_var hv0 a)
    rw [mul_inv_cancel₀ (hv0 a), gaussSeminorm_one hv hrpos, gaussSeminorm_var hv hrpos] at e
    exact eq_inv_of_mul_eq_one_right e.symm
  have hle1 : ∀ x ∈ D, gaussSeminorm i w v r x ≤ 1 := by
    let T1 : Subalgebra k B.K :=
      { carrier := {x | MemLaurentRing i w v x ∧ gaussSeminorm i w v r x ≤ 1}
        mul_mem' := fun {x y} hx hy => ⟨memLaurentRing_mul hx.1 hy.1, by
          rw [gaussSeminorm_mul hv hrpos hx.1 hy.1]; exact mul_le_one₀ hx.2 (gaussSeminorm_nonneg hv hrpos y) hy.2⟩
        add_mem' := fun {x y} hx hy => ⟨memLaurentRing_add hx.1 hy.1, (gaussSeminorm_add_le_max hv hrpos hx.1 hy.1).trans (max_le hx.2 hy.2)⟩
        algebraMap_mem' := fun c => by
          show MemLaurentRing i w v (algebraMap k B.K c) ∧ gaussSeminorm i w v r (algebraMap k B.K c) ≤ 1
          rw [← i.commutes c]
          exact ⟨memLaurentRing_algHom_apply (Subalgebra.algebraMap_mem _ c),
            by rw [gaussSeminorm_algHom_apply hv hrpos (Subalgebra.algebraMap_mem _ c)]; exact w.triv c⟩ }
    have hDT : D ≤ T1 := by
      apply Algebra.adjoin_le
      rintro x ((hx | ⟨a, rfl⟩) | hx)
      · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx
        exact ⟨memLaurentRing_algHom_apply (hRw hf), by rw [gaussSeminorm_algHom_apply hv hrpos (hRw hf)]; exact (hcen.2 f hf).1⟩
      · exact ⟨memLaurentRing_var a, by rw [gaussSeminorm_var hv hrpos]; exact (hrq a).2⟩
      · obtain ⟨a, f, hf, rfl⟩ := Set.mem_iUnion.1 hx
        have hfw : f ∈ w.R := hRw (powIdeal_subset hsubR _ hf)
        show MemLaurentRing i w v (i f / v a) ∧ gaussSeminorm i w v r (i f / v a) ≤ 1
        rw [div_eq_mul_inv]
        refine ⟨memLaurentRing_mul (memLaurentRing_algHom_apply hfw) (memLaurentRing_inv_var hv0 a), ?_⟩
        rw [gaussSeminorm_mul hv hrpos (memLaurentRing_algHom_apply hfw) (memLaurentRing_inv_var hv0 a), gaussSeminorm_algHom_apply hv hrpos hfw, hvinv, ← div_eq_mul_inv]
        exact (div_le_one (hrpos a)).2 ((hpow _ f hf).trans (hrq a).1)
    exact fun x hx => (hDT hx).2
  have hSN : IsNonarchimedeanMulSeminorm D (gaussSeminorm i w v r) :=
    ⟨gaussSeminorm_nonneg hv hrpos, gaussSeminorm_zero hv hrpos, gaussSeminorm_one hv hrpos,
      fun x hx y hy => gaussSeminorm_mul hv hrpos (hDL x hx) (hDL y hy),
      fun x hx y hy => gaussSeminorm_add_le_max hv hrpos (hDL x hx) (hDL y hy), hle1⟩
  obtain ⟨η, hηD, hην, -, -, -, -⟩ := hG.exists_pt hSN
  have hlocη := ((hB.spec_iff).1 hηD).2
  have hDη : D ≤ η.R := hlocη.1
  have hunitD : ∀ z ∈ D, gaussSeminorm i w v r z ≠ 0 → Desingularization.LogRegularModels.IsUnitIn η.R z := by
    intro z hz h0
    by_contra hn
    exact h0 (by rw [← hην z hz]; exact (η.supp z (hDη hz)).2 hn)
  have hWR : w.R ∈ Desingularization.LogRegularModels.spec R := (hV.gen hX hRX).2 ⟨hwX, hRw⟩
  have hlocW := ((hB.spec_iff).1 hWR).2
  have hνpos : ∀ f ∈ w.R, Desingularization.LogRegularModels.IsUnitIn w.R f → gaussSeminorm i w v r (i f) ≠ 0 := by
    intro f hf hu h0
    rw [gaussSeminorm_algHom_apply hv hrpos hf] at h0
    exact ((w.supp f hf).1 h0) hu
  have hEη : laurentRingAway i w.R v ≤ η.R := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · refine (sup_le (fun y hy => ?_) (Algebra.adjoin_le ?_) :
        w.R.map i ⊔ Algebra.adjoin k (Set.range v) ≤ η.R) hx
      · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hy
        obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hlocW.2 f hf
        have hu := hunitD (i b) (hgen1 b hb) (hνpos b (hRw hb) hbu)
        show i (a / b) ∈ η.R
        rw [map_div₀, div_eq_mul_inv]
        exact mul_mem (hDη (hgen1 a ha)) hu.2.2
      · rintro _ ⟨a, rfl⟩
        exact hDη (hgen2 a)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      have hm : (∏ a, v a) ∈ D := prod_mem fun a _ => hgen2 a
      have hmν : gaussSeminorm i w v r (∏ a, v a) ≠ 0 := by
        have e := gaussSeminorm_aeval hv hrpos (i := i) (w := w) (∏ a, MvPolynomial.X a)
        rw [aeval_prod_X, weightedGaussNorm_prod_X hrpos] at e
        rw [e]; exact (Finset.prod_pos fun a _ => hrpos a).ne'
      exact (hunitD _ hm hmν).2.2
  have hηE : η.R ∈ Desingularization.LogRegularModels.spec (laurentRingAway i w.R v) := hB.mid hηD hDE hEη
  have hηνE : ∀ x ∈ laurentRingAway i w.R v, η.v x = gaussSeminorm i w v r x := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hlocη.2 x (hEη hx)
    have hb0 : η.v b ≠ 0 := fun h0 => hbu.2.1 (by
      by_contra hb0'; exact ((η.supp b hbu.1).1 h0) hbu)
    have e1 : η.v (a / b) * η.v b = η.v a := by
      rw [← η.mul _ (hEη hx) _ hbu.1, div_mul_cancel₀ _ hbu.2.1]
    have e2 : gaussSeminorm i w v r (a / b) * gaussSeminorm i w v r b = gaussSeminorm i w v r a := by
      rw [← gaussSeminorm_mul hv hrpos (laurentRingAway_le_laurentSubalgebra i w v hv0 hx) (hDL b hb), div_mul_cancel₀ _ hbu.2.1]
    rw [hην a ha] at e1
    rw [hην b hb] at e1 hb0
    exact mul_right_cancel₀ hb0 (e1.trans e2.symm)
  have hvi : ∀ f ∈ w.R, η.v (i f) = w.v f := fun f hf =>
    (hηνE _ (algHom_mem_laurentRingAway i w.R v hf)).trans (gaussSeminorm_algHom_apply hv hrpos hf)
  have hunitW : ∀ f ∈ w.R, Desingularization.LogRegularModels.IsUnitIn η.R (i f) → Desingularization.LogRegularModels.IsUnitIn w.R f := by
    intro f hf hu
    by_contra hn
    have h0 := (w.supp f hf).2 hn
    rw [← hvi f hf] at h0
    exact ((η.supp _ hu.1).1 h0) hu
  have hcomap : ∀ f, i f ∈ η.R ↔ f ∈ w.R := fun f =>
    ⟨fun h => mem_of_algHom_mem_of_mem_spec hB i w.R v hv hηE hunitW h, fun h => hEη (algHom_mem_laurentRingAway i w.R v h)⟩
  have hres : ∀ f, w.v f = η.v (i f) := by
    intro f
    by_cases hf : f ∈ w.R
    · exact (hvi f hf).symm
    · rw [w.junk f hf, η.junk (i f) (fun h => hf ((hcomap f).1 h))]
  have hdom : Desingularization.LogRegularModels.Dominates η.R (w.R.map i) := by
    refine ⟨fun y hy => hEη (map_sup_adjoin_le_laurentRingAway i w.R v ((le_sup_left : w.R.map i ≤ _) hy)), fun y hy => ?_⟩
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hy1
    have hnu : ¬ Desingularization.LogRegularModels.IsUnitIn w.R f := fun hu => hy2 ((Desingularization.SemistableReduction.BallFamilies.CubeGaussExtension.isUnit_map_iff i w.R f).2 hu)
    have h0 : η.v (i f) = 0 := by rw [hvi f hf]; exact (w.supp f hf).2 hnu
    exact ⟨hEη (algHom_mem_laurentRingAway i w.R v hf), (η.supp _ (hEη (algHom_mem_laurentRingAway i w.R v hf))).1 h0⟩
  have hWpt : IsPoint w.R := by
    obtain ⟨A₀, hA₀, hWA, -⟩ := hV.pt hX hwX
    exact ⟨A₀, hA₀, hWA⟩
  have hnorm := mem_laurentRingAway_of_isIntegral i v hB hWpt hv hC.gen
  have hηB : η.R ∈ B.F.X := by
    rw [hC.X_eq]
    refine ⟨w.R, hwX, hdom, ?_⟩
    show η.R ∈ Desingularization.LogRegularModels.spec (cubeChart i w.R A.F.π v N)
    rw [cubeChart_eq_laurentRingAway i v N hsubW hw1 hv0 hnorm]
    exact hηE
  have hπη : (1 : B.K) ∈ B.F.π η.R := by
    rw [hC.π_eq _ hηB]
    exact Submodule.subset_span ⟨w.R, hwX, hdom, 1, hw1, (map_one i).symm⟩
  have hQE : cubeChart i R A.F.π v N ≤ laurentRingAway i w.R v :=
    Algebra.adjoin_le fun x hx => hnorm x (isIntegral_of_le hDE hx)
  have hQη : cubeChart i R A.F.π v N ≤ η.R := hQE.trans hEη
  have hQ1 : ∀ x ∈ cubeChart i R A.F.π v N, η.v x ≤ 1 := by
    have hle : cubeChart i R A.F.π v N ≤ subalgebraValuationLeOne η := by
      apply Algebra.adjoin_le
      intro x hx
      have hxη : x ∈ η.R := hQη (Algebra.subset_adjoin hx)
      exact ⟨hxη, valuation_le_one_of_isIntegral η hDη (fun y hy => by rw [hην y hy]; exact hle1 y hy) hxη hx⟩
    exact fun x hx => (hle hx).2
  obtain ⟨R', hR'Q, hcR'⟩ := hP.cen_ex hQη hQ1
  have hQR' : cubeChart i R A.F.π v N ≤ R' := ((hB.spec_iff).1 hR'Q).2.1
  have hR'B : R' ∈ B.F.X := by
    rw [hC.X_eq]
    refine ⟨R, hRX, ⟨fun y hy => hQR' (le_normalize _ (Algebra.subset_adjoin (Or.inl (Or.inl hy)))),
      fun y hy => ?_⟩, hR'Q⟩
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hy1
    have hnu : ¬ Desingularization.LogRegularModels.IsUnitIn R f := fun hu => hy2 ((Desingularization.SemistableReduction.BallFamilies.CubeGaussExtension.isUnit_map_iff i R f).2 hu)
    have hlt : w.v f < 1 := (hcen.2 f hf).2.2 hnu
    have hmem : i f ∈ R' := hQR' (le_normalize _ (hgen1 f hf))
    rw [hres f] at hlt
    exact ⟨hmem, (hcR'.2 (i f) hmem).2.1 hlt⟩
  refine ⟨η, ⟨hηB, hπη, R', hR'B, hcR'⟩, ⟨?_, hres⟩, fun a => ?_⟩
  · ext f
    exact (hcomap f).symm
  · rw [hην (v a) (hgen2 a), gaussSeminorm_var hv hrpos]
end Desingularization.SemistableReduction.BallFamilies
