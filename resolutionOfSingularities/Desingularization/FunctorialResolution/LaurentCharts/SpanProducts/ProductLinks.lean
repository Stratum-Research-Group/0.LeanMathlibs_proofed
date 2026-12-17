import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.IntegralClosureOfSets
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHomogeneousElements
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingIntegralClosures
namespace Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.ProductLinks
universe u

section

open AddMonoidAlgebra

section

variable {L : Type u} [Field L] {A : Type u} [CommRing A] [Algebra A L]

private theorem adjoin_subset_adjoin_int {X T : Set L} (hA : ∀ a : A, algebraMap A L a ∈ X) :
    (Algebra.adjoin A (X ∪ T) : Set L) ⊆ Algebra.adjoin ℤ (X ∪ T) := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap a => exact Algebra.subset_adjoin (Or.inl (hA a))
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

private theorem prop_pow_of_mul_closed (Hom : L → Prop) (hmul : ∀ x y, Hom x → Hom y → Hom (x * y)) (hone : Hom 1) {x : L}
    (hx : Hom x) (n : ℕ) : Hom (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hone
  | succ n ih => rw [pow_succ]; exact hmul _ _ ih hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.exists_homogeneous_replacing_inv {X : Set L} (hX : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet X ⊆ X) (hA : ∀ a : A, algebraMap A L a ∈ X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (τ t : ι → L) (hτt : ∀ D, τ D * t D = 1)
    {g : L} (hg : g ∈ X) (hg0 : g ≠ 0) (ht : ∀ D, t D ∈ Algebra.adjoin A (X ∪ {g⁻¹}))
    {h : L} (hh0 : h ≠ 0)
    (hh : h ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A L) ∪
      (((Algebra.adjoin A (X ∪ {g⁻¹}) : Set L) ∪ Set.range τ) ∪ Set.range t)))
    (Hom : L → Prop) (hmul : ∀ x y, Hom x → Hom y → Hom (x * y)) (hone : Hom 1) (hgH : Hom g)
    (htH : ∀ D, Hom (t D)) (hhH : Hom h) :
    ∃ g' : L, Hom g' ∧ g' ∈ X ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet ((Set.range (algebraMap A L) ∪
        (((Algebra.adjoin A (X ∪ {g⁻¹}) : Set L) ∪ Set.range τ) ∪ Set.range t)) ∪ {h⁻¹}) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A L) ∪
        (((Algebra.adjoin A (X ∪ {g'⁻¹}) : Set L) ∪ Set.range τ) ∪ Set.range t)) ∧
      ∀ D, t D ∈ Algebra.adjoin A (X ∪ {g'⁻¹}) := by
  classical
  have ht0 : ∀ D, t D ≠ 0 := fun D h0 => by have := hτt D; rw [h0, mul_zero] at this; exact zero_ne_one this
  have hτe : ∀ D, τ D = (t D)⁻¹ := fun D => eq_inv_of_mul_eq_one_left (hτt D)
  have hex : ∀ D, ∃ N, g ^ N * t D ∈ X := fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_adjoin_insert_inv hX hg (adjoin_subset_adjoin_int hA (ht D))
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_uniform_bound (fun D N => g ^ N * t D ∈ X)
    (fun D n hn => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mul_mem_of_le hX hg hn (n + 1) (Nat.le_succ n)) hex
  have hx : ∀ D, g ^ N * t D ∈ X := fun D => hN D N le_rfl
  have hx0 : ∀ D, g ^ N * t D ≠ 0 := fun D => mul_ne_zero (pow_ne_zero _ hg0) (ht0 D)
  set G : L := g * ∏ D, (g ^ N * t D) with hGdef
  have hG : G ∈ X := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset hX hg (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.prod_mem_of_integralClosureSet_subset hX _ _ fun D _ => hx D)
  have hP0 : (∏ D, (g ^ N * t D)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun D _ => hx0 D
  have hG0 : G ≠ 0 := mul_ne_zero hg0 hP0
  have hXG : X ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (X ∪ {G⁻¹}) := fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl hx)
  have hGi : G⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (X ∪ {G⁻¹}) := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr rfl)
  have hAG : ∀ a : A, algebraMap A L a ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (X ∪ {G⁻¹}) := fun a => hXG (hA a)
  have hginv : g⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (X ∪ {G⁻¹}) := by
    have e : g⁻¹ = G⁻¹ * ∏ D, (g ^ N * t D) := by rw [hGdef]; field_simp
    rw [e]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet hGi (hXG (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.prod_mem_of_integralClosureSet_subset hX _ _ fun D _ => hx D))
  have hadj : (Algebra.adjoin A (X ∪ {g⁻¹}) : Set L) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (X ∪ {G⁻¹}) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.adjoin_subset_integralClosureSet hAG (Set.union_subset hXG (Set.singleton_subset_iff.2 hginv))
  have hτG : ∀ D, τ D ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (X ∪ {G⁻¹}) := by
    intro D
    have hpe := Finset.mul_prod_erase Finset.univ (fun D => g ^ N * t D) (Finset.mem_univ D)
    have hE0 : (∏ D' ∈ Finset.univ.erase D, (g ^ N * t D')) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun D' _ => hx0 D'
    have e : τ D = g ^ N * (G⁻¹ * (g * ∏ D' ∈ Finset.univ.erase D, (g ^ N * t D'))) := by
      rw [hτe D, hGdef, ← hpe]
      field_simp
    rw [e]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (hXG (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mem_of_integralClosureSet_subset hX hg N)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet hGi (hXG (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset hX hg (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.prod_mem_of_integralClosureSet_subset hX _ _ fun D' _ => hx D'))))
  have hRbG : (Set.range (algebraMap A L) ∪
      (((Algebra.adjoin A (X ∪ {g⁻¹}) : Set L) ∪ Set.range τ) ∪ Set.range t)) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (X ∪ {G⁻¹}) := by
    rintro z (⟨a, rfl⟩ | ((hz | ⟨D, rfl⟩) | ⟨D, rfl⟩))
    · exact hAG a
    · exact hadj hz
    · exact hτG D
    · exact hadj (ht D)
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_pow_mul_mem_of_mem_integralClosureSet_insert_inv hX hG (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset hRbG hh)
  set h' : L := G ^ M * h with hh'def
  have hh'0 : h' ≠ 0 := mul_ne_zero (pow_ne_zero _ hG0) hh0
  set g' : L := g * h' with hg'def
  have hg'0 : g' ≠ 0 := mul_ne_zero hg0 hh'0
  have hGH : Hom G := hmul _ _ hgH (Finset.prod_induction _ Hom hmul hone fun D _ =>
    hmul _ _ (prop_pow_of_mul_closed Hom hmul hone hgH N) (htH D))
  refine ⟨g', hmul _ _ hgH (hmul _ _ (prop_pow_of_mul_closed Hom hmul hone hGH M) hhH), _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset hX hg hM, ?_, ?_⟩
  · have hX' : X ⊆ (Algebra.adjoin A (X ∪ {g'⁻¹}) : Set L) := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hg'i : g'⁻¹ ∈ Algebra.adjoin A (X ∪ {g'⁻¹}) := Algebra.subset_adjoin (Or.inr rfl)
    have hXg : X ⊆ (Algebra.adjoin A (X ∪ {g⁻¹}) : Set L) := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hgi : g⁻¹ ∈ Algebra.adjoin A (X ∪ {g⁻¹}) := Algebra.subset_adjoin (Or.inr rfl)
    refine Set.Subset.antisymm (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset ?_) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset ?_)
    · have hginv' : g⁻¹ ∈ Algebra.adjoin A (X ∪ {g'⁻¹}) := by
        have e : g⁻¹ = g'⁻¹ * h' := by rw [hg'def]; field_simp
        rw [e]; exact Subalgebra.mul_mem _ hg'i (hX' hM)
      have hsub : (Algebra.adjoin A (X ∪ {g⁻¹}) : Set L) ⊆ Algebra.adjoin A (X ∪ {g'⁻¹}) :=
        Algebra.adjoin_le (Set.union_subset hX' (Set.singleton_subset_iff.2 hginv'))
      rintro z ((⟨a, rfl⟩ | ((hz | ⟨D, rfl⟩) | ⟨D, rfl⟩)) | hz)
      · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl ⟨a, rfl⟩)
      · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inl (Or.inl (hsub hz))))
      · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inl (Or.inr ⟨D, rfl⟩)))
      · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inr ⟨D, rfl⟩))
      · rw [Set.mem_singleton_iff] at hz
        have e : z = g'⁻¹ * (g * G ^ M) := by rw [hz, hg'def, hh'def]; field_simp
        rw [e]
        exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inl (Or.inl (Subalgebra.mul_mem _ hg'i
          (hX' (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset hX hg (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mem_of_integralClosureSet_subset hX hG M)))))))
    · set S : Set L := (Set.range (algebraMap A L) ∪
        (((Algebra.adjoin A (X ∪ {g⁻¹}) : Set L) ∪ Set.range τ) ∪ Set.range t)) ∪ {h⁻¹} with hSdef
      have hgS : g⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (Or.inr (Or.inl (Or.inl hgi))))
      have hXS : X ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (Or.inr (Or.inl (Or.inl (hXg hx)))))
      have hτS : ∀ D, τ D ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (Or.inr (Or.inl (Or.inr ⟨D, rfl⟩))))
      have hhS : h⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr rfl)
      have hGiS : G⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := by
        have e : G⁻¹ = g⁻¹ * ∏ D, ((g⁻¹) ^ N * τ D) := by
          rw [hGdef, mul_inv, ← Finset.prod_inv_distrib]
          congr 1
          refine Finset.prod_congr rfl fun D _ => ?_
          rw [hτe D, mul_inv, inv_pow]
        rw [e]
        exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet hgS (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.prod_mem_integralClosureSet _ _ fun D _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mem_integralClosureSet hgS N) (hτS D))
      have hg'S : g'⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := by
        have e : g'⁻¹ = g⁻¹ * ((G⁻¹) ^ M * h⁻¹) := by rw [hg'def, hh'def, mul_inv, mul_inv, inv_pow]
        rw [e]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet hgS (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.pow_mem_integralClosureSet hGiS M) hhS)
      have hadj' : (Algebra.adjoin A (X ∪ {g'⁻¹}) : Set L) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S :=
        _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.adjoin_subset_integralClosureSet (fun a => hXS (hA a)) (Set.union_subset hXS (Set.singleton_subset_iff.2 hg'S))
      rintro z (⟨a, rfl⟩ | ((hz | ⟨D, rfl⟩) | ⟨D, rfl⟩))
      · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (Or.inl ⟨a, rfl⟩))
      · exact hadj' hz
      · exact hτS D
      · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (Or.inr (Or.inr ⟨D, rfl⟩)))
  · intro D
    have hg'i : g'⁻¹ ∈ Algebra.adjoin A (X ∪ {g'⁻¹}) := Algebra.subset_adjoin (Or.inr rfl)
    have e1 : g'⁻¹ * h' = g⁻¹ := by rw [hg'def]; field_simp
    have e : t D = (g ^ N * t D) * (g'⁻¹ * h') ^ N := by
      rw [e1, mul_comm (g ^ N), mul_assoc, ← mul_pow, mul_inv_cancel₀ hg0, one_pow, mul_one]
    rw [e]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hx D)))
      (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ hg'i (Algebra.subset_adjoin (Or.inl hM))) N)

end

end

end Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.ProductLinks
