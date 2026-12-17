import Desingularization.SemistableReduction.LocalDominatingModels.LaurentMonomialLocalization
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LaurentMonomials
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.TorusWeightIsMonomial
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TorusWeightIsMonomial.exists_isLocalizationOf_adjoin_laurentMonomials (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {A3 y' R' : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {yy : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : IsEtaleLogChart π A3 e Q yy W a₀) (hy' : y' ∈ Desingularization.LogRegularModels.spec A3) (hπy' : π y' ⊆ y') (hLogBlowupPoint : IsLogBlowupPoint π y' R') :
    ∃ Q'' : AddSubmonoid (Fin r → ℤ), Q ≤ Q'' ∧
      IsLocalizationOf (Algebra.adjoin k ((A3 : Set K) ∪ {f | ∃ q ∈ Q'', f = laurentMonomial e q})) R' ∧
      ∀ q ∈ Q'', laurentMonomial e q ∈ R' ∧ ∀ f ∈ π y', f ∈ Desingularization.LogRegularModels.radical R' {laurentMonomial e q} := by
  classical
  have hB := L.base
  have hA3y' : A3 ≤ y' := le_of_mem_spec hB hy'
  obtain ⟨hdom, E, hEf, hE, hR'⟩ := hLogBlowupPoint
  have hform := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TorusWeightIsMonomial.exists_isUnitIn_div_laurentMonomial L hLC hy'
  have hE' : ∀ x ∈ E, ∃ q ∈ Q, ∃ q' ∈ Q, ∃ w, Desingularization.LogRegularModels.IsUnitIn y' w ∧ x = w * laurentMonomial e (q - q') := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hE x hx
    obtain ⟨q, hq, hqu⟩ := hform a ha
    obtain ⟨q', hq', hq'u⟩ := hform b hb
    refine ⟨q, hq, q', hq', (a / laurentMonomial e q) / (b / laurentMonomial e q'), ?_, ?_⟩
    · rw [div_eq_mul_inv]; exact LogBlowupPoint.isUnitIn_mul hqu (LogBlowupPoint.isUnitIn_inv hq'u)
    · have := laurentMonomial_ne_zero e q; have := laurentMonomial_ne_zero e q'; have := hb.2.1
      rw [laurentMonomial_sub]; field_simp
  choose! qa hqa qb hqb w hw hxw using hE'
  let qd : K → Fin r → ℤ := fun x => qa x - qb x
  let E' : Set K := (fun x => laurentMonomial e (qd x)) '' E
  have hadj : Algebra.adjoin k ((y' : Set K) ∪ E) = Algebra.adjoin k ((y' : Set K) ∪ E') := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x (hx | hx)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · rw [hxw x hx]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hw x hx).1))
          (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
    · apply Algebra.adjoin_le
      rintro x (hx | ⟨x0, hx0, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · have h := hxw x0 hx0
        have hw0 := (hw x0 hx0).2.1
        have : laurentMonomial e (qd x0) = (w x0)⁻¹ * x0 := by
          rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hw0]; exact h
        show laurentMonomial e (qd x0) ∈ _
        rw [this]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hw x0 hx0).2.2))
          (Algebra.subset_adjoin (Or.inr hx0))
  let Ex : Set (Fin r → ℤ) := qd '' E
  let Q'' : AddSubmonoid (Fin r → ℤ) := saturation (Q ⊔ AddSubmonoid.closure Ex)
  have hQQ'' : Q ≤ Q'' := le_sup_left.trans (le_saturation _)
  have hExQ'' : ∀ x ∈ E, qd x ∈ Q'' := fun x hx =>
    le_saturation _ (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure ⟨x, hx, rfl⟩))
  have hfg : Q''.FG := saturation_fg _ (AddSubmonoid.FG.sup hLC.2.1
    ((AddSubmonoid.fg_iff _).2 ⟨Ex, rfl, hEf.image _⟩))
  obtain ⟨hN, -⟩ := L.chartSat K π (fun _ => {laurentMonomial e a₀}) A3 r c d e Q Q'' yy W a₀ hLC hQQ'' hfg
    (mem_saturation_of_nsmul_mem _) (fun _ _ => rfl)
  have h1 : IsLocalizationOf A3 y' := (hB.spec_iff.1 hy').2
  have h3 := LogBlowupPoint.isLocalizationOf_normalization hB L.icl (LogBlowupPoint.isLocalizationOf_adjoin h1 E')
  have h4 : IsLocalizationOf (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((y' : Set K) ∪ E))) R' := (hB.spec_iff.1 hR').2
  have hR'N : IsNormal R' := LogBlowupPoint.isNormal_of_isLocalizationOf hB L.icl h4 (LogBlowupPoint.isNormal_normalization hB _)
  rw [hadj] at h4
  have h5 := LogBlowupPoint.isLocalizationOf_trans h3 h4
  set D'' := Algebra.adjoin k ((A3 : Set K) ∪ {f | ∃ q ∈ Q'', f = laurentMonomial e q}) with hD''
  have hle1 : Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((A3 : Set K) ∪ E')) ≤ D'' := by
    refine LogBlowupPoint.normalization_le hB (Algebra.adjoin_le ?_) hN
    rintro x (hx | ⟨x0, hx0, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · exact Algebra.subset_adjoin (Or.inr ⟨qd x0, hExQ'' x0 hx0, rfl⟩)
  have hA3R' : A3 ≤ R' := hA3y'.trans hdom.1
  have hE'R' : ∀ x ∈ E, laurentMonomial e (qd x) ∈ R' := fun x hx =>
    h4.1 (LogBlowupPoint.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
  have hch := laurentMonomial_mem_and_mem_radical hB hLC hy' hπy'
  have hsup : ∀ p ∈ Q ⊔ AddSubmonoid.closure Ex, laurentMonomial e p ∈ R' ∧ ∀ f ∈ π y', f ∈ Desingularization.LogRegularModels.radical R' {laurentMonomial e p} := by
    have hQp : ∀ p ∈ Q, laurentMonomial e p ∈ R' ∧ ∀ f ∈ π y', f ∈ Desingularization.LogRegularModels.radical R' {laurentMonomial e p} := fun p hp =>
      ⟨hA3R' (hch p hp).1, fun f hf => mem_radical_singleton_of_le hdom.1 ((hch p hp).2 f hf)⟩
    have hcl : ∀ p ∈ AddSubmonoid.closure Ex, laurentMonomial e p ∈ R' ∧ ∀ f ∈ π y', f ∈ Desingularization.LogRegularModels.radical R' {laurentMonomial e p} := by
      intro p hp
      induction hp using AddSubmonoid.closure_induction with
      | mem p hp =>
        obtain ⟨x, hx, rfl⟩ := hp
        refine ⟨hE'R' x hx, fun f hf => ?_⟩
        refine mem_radical_singleton_of_eq_mul ((hQp _ (hqa x hx)).2 f hf) (hQp _ (hqb x hx)).1 ?_
        rw [show qa x = qb x + qd x by simp [qd], laurentMonomial_add]
      | zero => rw [laurentMonomial_zero]; exact ⟨R'.one_mem, fun f hf => mem_radical_singleton_one (hdom.1 (hπy' hf))⟩
      | add p p' _ _ hp hp' =>
        rw [laurentMonomial_add]; exact ⟨R'.mul_mem hp.1 hp'.1, fun f hf => mem_radical_singleton_mul (hp.2 f hf) (hp'.2 f hf)⟩
    intro p hp
    obtain ⟨p1, hp1, p2, hp2, rfl⟩ := AddSubmonoid.mem_sup.1 hp
    rw [laurentMonomial_add]
    exact ⟨R'.mul_mem (hQp p1 hp1).1 (hcl p2 hp2).1,
      fun f hf => mem_radical_singleton_mul ((hQp p1 hp1).2 f hf) ((hcl p2 hp2).2 f hf)⟩
  have hQ''R : ∀ q ∈ Q'', laurentMonomial e q ∈ R' ∧ ∀ f ∈ π y', f ∈ Desingularization.LogRegularModels.radical R' {laurentMonomial e q} := by
    intro q hq
    obtain ⟨n, hn, hnq⟩ := mem_saturation.1 hq
    have h := hsup _ hnq
    rw [laurentMonomial_nsmul] at h
    have hm : laurentMonomial e q ∈ R' := mem_of_pow_mem_of_isNormal hR'N hn h.1
    exact ⟨hm, fun f hf => mem_radical_singleton_of_mem_radical_pow hn (h.2 f hf) hm⟩
  have hD''R : D'' ≤ R' := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨q, hq, rfl⟩)
    · exact hA3R' hx
    · exact (hQ''R q hq).1
  exact ⟨Q'', hQQ'', isLocalizationOf_of_le h5 hle1 hD''R, hQ''R⟩

end Desingularization.SemistableReduction.Cubes.TorusWeightIsMonomial
