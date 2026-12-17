import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.TiltChartSurjection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.MonomialFactorization
section
section
open IsLocalRing
universe u

section
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.isUnitIn_of_isUnit {R : Subalgebra kb Kb} (w : R) (hw : IsUnit w) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (w : Kb) := by
  obtain ⟨w', hw'⟩ := isUnit_iff_exists_inv.1 hw
  have h1 : (w : Kb) * (w' : Kb) = 1 := by rw [← Subalgebra.coe_mul, hw', Subalgebra.coe_one]
  have h0 : (w : Kb) ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨w.2, h0, ?_⟩
  rw [eq_inv_of_mul_eq_one_right h1 |>.symm]
  exact w'.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.prod_orderIsoOfFin_eq_prod {M : Type*} [CommMonoid M] {n : ℕ} (s : Finset (Fin n)) (g : Fin n → M)
    (hg : ∀ l ∉ s, g l = 1) : ∏ i : Fin s.card, g ((s.orderIsoOfFin rfl i : s) : Fin n) = ∏ l, g l := by
  have h1 : ∏ i : Fin s.card, g ((s.orderIsoOfFin rfl i : s) : Fin n) = ∏ j : s, g (j : Fin n) :=
    Equiv.prod_comp (s.orderIsoOfFin rfl).toEquiv (fun j : s => g (j : Fin n))
  rw [h1, Finset.prod_coe_sort]
  exact Finset.prod_subset (Finset.subset_univ s) (fun l _ hl => hg l hl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.orderIsoOfFin_coe_eq_orderEmbOfFin {n : ℕ} (s : Finset (Fin n)) (i : Fin s.card) :
    ((s.orderIsoOfFin rfl i : s) : Fin n) = s.orderEmbOfFin rfl i := by
  simp [Finset.coe_orderIsoOfFin_apply]

variable {Rb : Subalgebra kb Kb} [IsLocalRing Rb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.eq_unit_mul_monomial_of_dvd (hMP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DvdMonomialIsUnitMulMonomial.{u}) (hreg : IsRegularLocalRing Rb) {n : ℕ} (xs : Finset (Fin n))
    (x : Fin n → Kb) (hxR : ∀ l ∈ xs, x l ∈ Rb) (hm : ∀ l : xs, (⟨x l, hxR l l.2⟩ : Rb) ∈ maximalIdeal Rb)
    (hli : LinearIndependent (ResidueField Rb) (fun l : xs => (maximalIdeal Rb).toCotangent ⟨_, hm l⟩))
    (α : Fin n → ℕ) (hα : ∀ l ∉ xs, α l = 0) (d : Kb) (hd : d ∈ Rb) (r : Kb) (hr : r ∈ Rb)
    (hdiv : ∏ l, x l ^ α l = d * r) :
    ∃ a : Fin n → ℕ, (∀ l ∉ xs, a l = 0) ∧ ∃ w : Kb, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb w ∧ d = w * ∏ l, x l ^ a l := by
  classical
  have := hreg
  set e := xs.orderIsoOfFin rfl
  let y : Fin xs.card → Rb := fun i => ⟨x (e i), hxR _ (e i).2⟩
  have hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters y := ⟨fun i => hm (e i), hli.comp (fun i => e i) e.injective⟩
  have hdvd : (⟨d, hd⟩ : Rb) ∣ ∏ i, y i ^ α (e i) := by
    refine ⟨⟨r, hr⟩, Subtype.ext ?_⟩
    have : ((∏ i, y i ^ α (e i) : Rb) : Kb) = ∏ i : Fin xs.card, x (e i) ^ α (e i) := by
      simp [y]
    rw [this, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.prod_orderIsoOfFin_eq_prod xs (fun l => x l ^ α l) (fun l hl => by rw [hα l hl, pow_zero]), hdiv]
    simp
  obtain ⟨μ, w, hwu, hdw, -⟩ := hMP Rb xs.card y (fun i => α (e i)) ⟨d, hd⟩ hy hdvd
  refine ⟨fun l => if h : l ∈ xs then μ (e.symm ⟨l, h⟩) else 0, fun l hl => by simp [hl], (w : Kb),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.isUnitIn_of_isUnit w hwu, ?_⟩
  have hd' : d = (w : Kb) * ∏ i : Fin xs.card, x (e i) ^ μ i := by
    have := congrArg Subtype.val hdw
    simpa [y] using this
  rw [hd']
  congr 1
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.prod_orderIsoOfFin_eq_prod xs (fun l => x l ^ (if h : l ∈ xs then μ (e.symm ⟨l, h⟩) else 0)) (fun l hl => by simp [hl])]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmem : ((e i : xs) : Fin n) ∈ xs := (e i).2
  change x (e i : Fin n) ^ μ i = x (e i : Fin n) ^ (if h : ((e i : xs) : Fin n) ∈ xs then μ (e.symm ⟨_, h⟩) else 0)
  rw [dif_pos hmem, Subtype.coe_eta, OrderIso.symm_apply_apply]

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.MonomialFactorization
