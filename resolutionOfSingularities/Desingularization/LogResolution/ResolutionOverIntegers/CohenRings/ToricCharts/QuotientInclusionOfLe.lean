import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AwayQuotientMaps
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace LocalizedQuotientPresentation
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

noncomputable def residueLiftOfKerLe {κ S : Type u} [Field κ] [CommRing S] (red : Λ →+* κ) (hred : Function.Surjective red)
    (g : Λ →+* S) (hg : RingHom.ker red ≤ RingHom.ker g) : κ →+* S :=
  red.liftOfSurjective hred ⟨g, hg⟩

theorem residueLiftOfKerLe_apply {κ S : Type u} [Field κ] [CommRing S] (red : Λ →+* κ) (hred : Function.Surjective red)
    (g : Λ →+* S) (hg : RingHom.ker red ≤ RingHom.ker g) (a : Λ) : residueLiftOfKerLe red hred g hg (red a) = g a :=
  RingHom.liftOfSurjective_comp_apply red hred ⟨g, hg⟩ a

noncomputable def quotientInclusionOfLe {S S' : Subalgebra Λ K} (hle : S ≤ S') {e : K} (he : e ∈ S) :
    S ⧸ Ideal.span {(⟨e, he⟩ : S)} →+* S' ⧸ Ideal.span {(⟨e, hle he⟩ : S')} :=
  Ideal.quotientMap _ (Subalgebra.inclusion hle).toRingHom (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_comap.mpr (Ideal.subset_span rfl))

theorem quotientInclusionOfLe_mk {S S' : Subalgebra Λ K} (hle : S ≤ S') {e : K} (he : e ∈ S) (x : S) :
    quotientInclusionOfLe hle he (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Subalgebra.inclusion hle x) :=
  Ideal.quotientMap_mk

theorem exists_isUnit_mul_quotientInclusionOfLe_eq {A R : Subalgebra Λ K} (hloc : IsLocalizationOf A R) {s e : K} (hsR : away A s ≤ R) (he : e ∈ away A s)
    (a : R ⧸ Ideal.span {(⟨e, hsR he⟩ : R)}) :
    ∃ x y, IsUnit (quotientInclusionOfLe hsR he y) ∧ a * quotientInclusionOfLe hsR he y = quotientInclusionOfLe hsR he x := by
  obtain ⟨⟨x0, hx0⟩, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', ha', b, hb, hbu, hx⟩ := hloc.2 x0 hx0
  refine ⟨Ideal.Quotient.mk _ ⟨a', AwayLocalization.le_away A s ha'⟩, Ideal.Quotient.mk _ ⟨b, AwayLocalization.le_away A s hb⟩, ?_, ?_⟩
  · rw [quotientInclusionOfLe_mk]
    exact ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit (⟨b, hbu.1⟩ : R)).mp hbu).map _
  · rw [quotientInclusionOfLe_mk, quotientInclusionOfLe_mk, ← map_mul]
    congr 1
    apply Subtype.ext
    show x0 * b = a'
    rw [hx]
    field_simp [hbu.2.1]

theorem exists_isUnit_mul_eq_zero_of_quotientInclusionOfLe_eq_zero {A R : Subalgebra Λ K} (hloc : IsLocalizationOf A R) {s e : K} (hsR : away A s ≤ R) (he : e ∈ away A s)
    (x : away A s ⧸ Ideal.span {(⟨e, he⟩ : away A s)}) (hx : quotientInclusionOfLe hsR he x = 0) :
    ∃ w, IsUnit (quotientInclusionOfLe hsR he w) ∧ w * x = 0 := by
  obtain ⟨⟨x0, hx0⟩, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientInclusionOfLe_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hx
  obtain ⟨⟨w, hw⟩, hwe⟩ := hx
  have hwe' : w * e = x0 := congrArg Subtype.val hwe
  obtain ⟨a', ha', b, hb, hbu, hwab⟩ := hloc.2 w hw
  refine ⟨Ideal.Quotient.mk _ ⟨b, AwayLocalization.le_away A s hb⟩, ?_, ?_⟩
  · rw [quotientInclusionOfLe_mk]
    exact ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit (⟨b, hbu.1⟩ : R)).mp hbu).map _
  · rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    refine ⟨⟨a', AwayLocalization.le_away A s ha'⟩, Subtype.ext ?_⟩
    show a' * e = b * x0
    rw [← hwe', hwab]
    field_simp [hbu.2.1]

noncomputable def unitMonomialHom {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (S : Subalgebra Λ K)
    (hem : ∀ q ∈ Q, unitMonomial e q ∈ S) : Multiplicative Q →* S where
  toFun a := ⟨unitMonomial e (Multiplicative.toAdd a : Q), hem _ (Multiplicative.toAdd a).2⟩
  map_one' := by apply Subtype.ext; simp [unitMonomial]
  map_mul' a b := by apply Subtype.ext; simp [unitMonomial, zpow_add, Finset.prod_mul_distrib]

theorem exists_surjective_mvPolynomial_away_quotient {κ : Type u} [Field κ] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (A : Subalgebra Λ K) (hA : A.FG)
    {s e : K} (he : e ∈ away A s) (red : Λ →+* κ)
    (fκ : κ →+* away A s ⧸ Ideal.span {(⟨e, he⟩ : away A s)}) (hfκ : ∀ a, fκ (red a) = algebraMap Λ _ a)
    (χ1 : Multiplicative Q →* away A s ⧸ Ideal.span {(⟨e, he⟩ : away A s)}) :
    ∃ (n : ℕ) (ψ1 : MvPolynomial (Fin n) (AddMonoidAlgebra κ Q) →+* away A s ⧸ Ideal.span {(⟨e, he⟩ : away A s)}),
      Function.Surjective ψ1 ∧ ∀ k, ψ1 (algebraMap (AddMonoidAlgebra κ Q) _ k) =
        AddMonoidAlgebra.liftNCRingHom fκ χ1 (fun _ _ => Commute.all _ _) k := by
  classical
  obtain ⟨G, hG⟩ := hA
  have hGA : ∀ g ∈ G, g ∈ away A s := fun g hg => AwayLocalization.le_away A s (hG ▸ Algebra.subset_adjoin hg)
  let gens : Fin (G.card + 1) → away A s ⧸ Ideal.span {(⟨e, he⟩ : away A s)} :=
    Fin.cons (Ideal.Quotient.mk _ ⟨s⁻¹, AwayLocalization.inv_mem_away A s⟩)
      (fun i => Ideal.Quotient.mk _ ⟨(G.equivFin.symm i : K), hGA _ (G.equivFin.symm i).2⟩)
  let ψ1 := MvPolynomial.eval₂Hom (AddMonoidAlgebra.liftNCRingHom fκ χ1 (fun _ _ => Commute.all _ _)) gens
  have hC : ∀ k, ψ1 (algebraMap (AddMonoidAlgebra κ Q) _ k) =
      AddMonoidAlgebra.liftNCRingHom fκ χ1 (fun _ _ => Commute.all _ _) k := fun k => by
    rw [MvPolynomial.algebraMap_eq]
    exact MvPolynomial.eval₂Hom_C _ gens k
  refine ⟨G.card + 1, ψ1, ?_, hC⟩
  let P : Subalgebra Λ K :=
    { carrier := {x | ∃ hx : x ∈ away A s, Ideal.Quotient.mk _ (⟨x, hx⟩ : away A s) ∈ ψ1.range}
      mul_mem' := by
        rintro x y ⟨hx, ⟨a, ha⟩⟩ ⟨hy, ⟨b, hb⟩⟩
        exact ⟨mul_mem hx hy, a * b, by rw [map_mul, ha, hb, ← map_mul]; rfl⟩
      add_mem' := by
        rintro x y ⟨hx, ⟨a, ha⟩⟩ ⟨hy, ⟨b, hb⟩⟩
        exact ⟨add_mem hx hy, a + b, by rw [RingHom.map_add, ha, hb, ← RingHom.map_add]; rfl⟩
      algebraMap_mem' := fun c => ⟨Subalgebra.algebraMap_mem _ c,
        algebraMap (AddMonoidAlgebra κ Q) _ (AddMonoidAlgebra.single (0 : Q) (red c)), by
        rw [hC, AddMonoidAlgebra.liftNCRingHom_single, ofAdd_zero, map_one, mul_one, hfκ]; rfl⟩ }
  have hAP : A ≤ P := by
    rw [← hG]
    refine Algebra.adjoin_le ?_
    intro g hg
    refine ⟨hGA g hg, MvPolynomial.X (Fin.succ (G.equivFin ⟨g, hg⟩)), ?_⟩
    simp only [ψ1, gens, MvPolynomial.eval₂Hom_X', Fin.cons_succ, Equiv.symm_apply_apply]
  have hsP : s⁻¹ ∈ P := ⟨AwayLocalization.inv_mem_away A s, MvPolynomial.X 0, by
    simp only [ψ1, gens, MvPolynomial.eval₂Hom_X', Fin.cons_zero]⟩
  have hP : away A s ≤ P := Algebra.adjoin_le (Set.union_subset hAP (Set.singleton_subset_iff.mpr hsP))
  intro z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨_, w, hw⟩ := hP hx
  exact ⟨w, hw⟩

end
end LocalizedQuotientPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
