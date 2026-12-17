import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddChartContainment
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChartGrading
universe u

section

open AddMonoidAlgebra

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_span {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra S) (T : Set S)
    (hT : ∀ t ∈ T, ∀ m (h : (single m ((t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S), (⟨_, h⟩ : S) ∈ Ideal.span T) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal S (Ideal.span T) := by
  classical
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero =>
    intro m h
    have : (⟨_, h⟩ : S) = 0 := Subtype.ext (by simp)
    rw [this]; exact Ideal.zero_mem _
  | add x y _ _ hx hy =>
    intro m h
    have hx' := hx m (hS x x.2 m)
    have hy' := hy m (hS y y.2 m)
    have : (⟨_, h⟩ : S) = ⟨_, hS x x.2 m⟩ + ⟨_, hS y y.2 m⟩ := Subtype.ext (by
      show single m ((((x + y : S) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).coeff m) = single m ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m) + single m ((y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m)
      rw [Subalgebra.coe_add, coeff_add, Finsupp.add_apply, single_add])
    rw [this]; exact Ideal.add_mem _ hx' hy'
  | smul a x _ hx =>
    intro m h
    have e : (⟨_, h⟩ : S) = ∑ b ∈ (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, ∑ d ∈ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support,
        if b + d = m then (⟨_, hS a a.2 b⟩ : S) * ⟨_, hS x x.2 d⟩ else 0 := by
      apply Subtype.ext
      simp only [smul_eq_mul, MulMemClass.coe_mul]
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_coeff_mul]
      push_cast
      refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun d _ => ?_))
      split_ifs <;> simp
    rw [e]
    refine Ideal.sum_mem _ (fun b _ => Ideal.sum_mem _ (fun d _ => ?_))
    split_ifs
    · exact Ideal.mul_mem_left _ _ (hx d _)
    · exact Ideal.zero_mem _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_traceIdeal {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) := by
  classical
  apply _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_span hR
  rintro x ⟨f, ⟨mf, hmf, hodd⟩, h, hh, hx⟩ m hm
  have hcol : ∀ b, ∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, (single b (h.coeff b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
    intro b g hg
    have ⟨mg, hmg, _⟩ := hg
    have h1 := hR _ (hh g hg) (b + mg)
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.eq_single_of_homogeneous hmg, single_mul_single]
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.eq_single_of_homogeneous hmg, coeff_mul_single_apply, add_neg_cancel_right] at h1
    exact h1
  have hcomp : (single m ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single (m - mf) (h.coeff (m - mf)) := by
    rw [hx, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.eq_single_of_homogeneous hmf, coeff_single_mul_apply, single_mul_single, add_sub_cancel, neg_add_eq_sub]
  have hx' : (⟨_, hm⟩ : R) ∈ {x : R | ∃ f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, ∃ h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r, (∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, h * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) ∧
      (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * h} := ⟨f, ⟨mf, hmf, hodd⟩, _, hcol _, hcomp⟩
  exact Ideal.subset_span hx'

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isNoetherianRing_idealBlowupChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [hRn : IsNoetherianRing R] (J : Ideal R) (c : K)
    (n : Fin r → ℤ) : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) := by
  classical
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian J : J.FG)
  let T' : Subalgebra R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := Algebra.adjoin R ((F.image (fun f : R => (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) : Finset _) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
  have hfg : T'.FG := Subalgebra.fg_adjoin_finset _
  have : Algebra.FiniteType R T' := (Subalgebra.fg_iff_finiteType T').mp hfg
  have : IsNoetherianRing T' := Algebra.FiniteType.isNoetherianRing R T'
  have hsub : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n).toSubring = T'.toSubring := by
    apply le_antisymm
    · intro x hx
      change x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n at hx
      change x ∈ T'
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with hx | ⟨f, hf, rfl⟩
        · exact Subalgebra.algebraMap_mem T' (⟨x, hx⟩ : R)
        · have hfI : f ∈ Submodule.span R (F : Set R) := hF ▸ hf
          obtain ⟨a, -, hsum⟩ := Submodule.mem_span_finset.mp hfI
          rw [← hsum]
          push_cast
          rw [Finset.sum_mul]
          refine Subalgebra.sum_mem _ (fun g hg => ?_)
          rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]
          exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem T' (a g))
            (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg)))
      | algebraMap a => exact Subalgebra.algebraMap_mem T' (algebraMap k R a)
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    · intro x hx
      change x ∈ T' at hx
      change x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
        obtain ⟨f, hf, rfl⟩ := hx
        exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mul_monomialInverse_mem_idealBlowupChart (hF ▸ Submodule.subset_span hf)
      | algebraMap a => exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart a.2
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  exact isNoetherianRing_of_ringEquiv T' (RingEquiv.subringCongr hsub).symm

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousOfDegree_pow_single (n : Fin r → ℤ) (c : K) (N : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N) (N • n) := by
  induction N with
  | zero => rw [pow_zero, zero_smul, AddMonoidAlgebra.one_def]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_single 0 1
  | succ N ih => rw [pow_succ, succ_nsmul]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_mul ih (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_single n c)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart_weight_apply_eq_zero {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {J : Ideal R} {c : K} {n : Fin r → ℤ} (hc : c ≠ 0)
    (hz : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (Dset : Finset (Fin r))
    (hw : ∀ f ∈ R, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 → ∀ D ∉ Dset, lam D = 0) :
    ∀ f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 → ∀ D ∉ Dset, lam D = 0 := by
  intro f hf lam hl hf0 D hD
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_mul_pow_mem_of_mem_idealBlowupChart hc hz hf
  have hg0 : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 := by
    intro h; have := congrArg (fun x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => x.coeff n) h; simp [coeff_single] at this; exact hc this
  have h1 := hw _ hN (lam + N • n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_mul hl (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousOfDegree_pow_single n c N)) (mul_ne_zero hf0 (pow_ne_zero _ hg0)) D hD
  have h2 := hw _ hz n (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_single n c) hg0 D hD
  simp only [Pi.add_apply, Pi.smul_apply, h2, smul_zero, add_zero] at h1
  exact h1

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChartGrading
