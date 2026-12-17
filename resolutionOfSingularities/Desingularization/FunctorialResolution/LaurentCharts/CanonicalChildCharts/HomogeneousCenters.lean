import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceGeneratorBaseChange
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.HomogeneousSubidealPrime
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.MonomialInversion
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.RegularFlatMaps
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.HomogeneousCenters
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.isHomogeneous_sInf {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (S : Set (Ideal R)) (h : ∀ P ∈ S, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (sInf S) :=
  fun f hf n hn => Submodule.mem_sInf.2 fun P hP => h P hP f (Submodule.mem_sInf.1 hf P hP) n hn

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.isHomogeneous_gradedCenter (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.isHomogeneous_sInf _ (fun _ hP => hP.2.1)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.isHomogeneous_colon {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {J : Ideal R} (hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R J)
    {x : R} {d : Fin r → ℤ} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) d) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (J.colon ({x} : Set R)) := by
  intro y hy n hn
  rw [Submodule.mem_colon_singleton] at hy ⊢
  have h1 := hJ (y • x) hy (n + d) (hR _ (y • x).2 (n + d))
  have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((y • x : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (n + d) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
    rw [smul_eq_mul, Subalgebra.coe_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous _ _ d hx, add_sub_cancel_right]
  convert h1 using 1
  apply Subtype.ext
  rw [smul_eq_mul, Subalgebra.coe_mul]
  exact e.symm

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.le_of_homogeneous_localizations {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {I J : Ideal R} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R I)
    (hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R J)
    (h : ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P →
      I.map (algebraMap R (Localization.AtPrime P)) ≤ J.map (algebraMap R (Localization.AtPrime P))) : I ≤ J := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneousIdeal_eq_span_homogeneous R hR I hI]
  refine Ideal.span_le.2 ?_
  rintro x ⟨hxI, d, hd⟩
  by_contra hxJ
  have hC := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.isHomogeneous_colon hR hJ hd
  have hCt : J.colon ({x} : Set R) ≠ ⊤ := by
    intro e
    have h1 : (1 : R) ∈ J.colon ({x} : Set R) := e ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, one_smul] at h1
    exact hxJ h1
  obtain ⟨M, hM, hCM⟩ := Ideal.exists_le_maximal _ hCt
  have := hM.isPrime
  have hPp : (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R M).IsPrime := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isPrime_homogeneousSubideal R hR M
  have hCP : J.colon ({x} : Set R) ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R M := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_homogeneousSubideal R hR hC hCM
  have hx := h (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R M) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_homogeneousSubideal R hR M) (Ideal.mem_map_of_mem _ hxI)
  rw [IsLocalization.mem_map_algebraMap_iff (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R M).primeCompl] at hx
  obtain ⟨⟨j, s⟩, hjs⟩ := hx
  rw [← map_mul, IsLocalization.eq_iff_exists (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R M).primeCompl] at hjs
  obtain ⟨c, hc⟩ := hjs
  have hmem : (c : R) * s ∈ J.colon ({x} : Set R) := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    have : (c : R) * s * x = c * j := by rw [← hc]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ j.2
  exact ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R M).primeCompl.mul_mem c.2 s.2) (hCP hmem)

section

variable {A A' : Type u} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A']
  [Algebra k (FractionRing A)] [Algebra k (FractionRing A')]

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.laurentMapAlgHom (φ : FractionRing A →+* FractionRing A')
    (hφ : ∀ c : k, φ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r →ₐ[k] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r :=
  { _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ with
    commutes' := fun c => by
      show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (single 0 (algebraMap k (FractionRing A) c)) = single 0 (algebraMap k (FractionRing A') c)
      simp [mapRingHom_single, hφ] }

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.map_mem_of_generators_mem {S : Type u} [CommRing S] [Algebra A S] (s : Set S) (hs : Algebra.adjoin A s = ⊤)
    (f : S →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) (T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) (hsT : ∀ y ∈ s, f y ∈ T)
    (hAT : ∀ x : A, f (algebraMap A S x) ∈ T) (y : S) : f y ∈ T := by
  have hy : y ∈ Algebra.adjoin A s := hs ▸ Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hsT x hx
  | algebraMap x => exact hAT x
  | add x y _ _ h1 h2 => rw [map_add]; exact T.add_mem h1 h2
  | mul x y _ _ h1 h2 => rw [map_mul]; exact T.mul_mem h1 h2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.baseChange_fg (b : A →+* A') (hb : b.Smooth) (φ : FractionRing A →+* FractionRing A')
    (hφb : ∀ x, φ (algebraMap A (FractionRing A) x) = algebraMap A' (FractionRing A') (b x))
    (hφ : ∀ c : k, φ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
    (a : A') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hRf : Algebra.FiniteType k R)
    (hA : ∀ x : A, single 0 (algebraMap A (FractionRing A) x) ∈ R) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}) R).FG := by
  classical
  letI : Algebra A A' := b.toAlgebra
  have : Algebra.Smooth A A' := hb
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType A A').out
  obtain ⟨t, ht⟩ := (Subalgebra.fg_iff_finiteType R).2 hRf
  set f : A' →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r := (singleZeroRingHom).comp (algebraMap A' (FractionRing A'))
  set F : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) := ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.laurentMapAlgHom (r := r) φ hφ) '' (t : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ∪ f '' (s : Set A') ∪
    {single 0 (algebraMap A' (FractionRing A') a)⁻¹}
  have hFfin : F.Finite := ((t.finite_toSet.image _).union (s.finite_toSet.image _)).union (Set.finite_singleton _)
  have hΨR : ∀ x ∈ R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ x ∈ Algebra.adjoin k F := by
    intro x hx
    have h1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.laurentMapAlgHom (r := r) φ hφ x ∈ (Algebra.adjoin k (t : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))).map (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.laurentMapAlgHom φ hφ) :=
      ⟨x, ht ▸ hx, rfl⟩
    rw [AlgHom.map_adjoin] at h1
    exact Algebra.adjoin_mono (fun y hy => Or.inl (Or.inl hy)) h1
  have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}) R =
      Algebra.adjoin k F := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · rintro _ ⟨x, hx, rfl⟩
        show ofCoeff _ ∈ _
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq]
        exact hΨR x hx
      · rintro _ ⟨z, hz, rfl⟩
        rcases hz with ⟨y, rfl⟩ | hz
        · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.map_mem_of_generators_mem (s : Set A') hs f (Algebra.adjoin k F)
            (fun y hy => Algebra.subset_adjoin (Or.inl (Or.inr ⟨y, hy, rfl⟩))) ?_ y
          intro x
          have e2 : f (algebraMap A A' x) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (single 0 (algebraMap A (FractionRing A) x)) := by
            simp [f, mapRingHom_single, hφb, RingHom.algebraMap_toAlgebra]
          rw [e2]
          exact hΨR _ (hA x)
        · rw [Set.mem_singleton_iff] at hz
          rw [hz]
          exact Algebra.subset_adjoin (Or.inr rfl)
    · refine Algebra.adjoin_le (Set.union_subset (Set.union_subset ?_ ?_) ?_)
      · rintro _ ⟨x, hx, rfl⟩
        have hxR : x ∈ R := by rw [← ht]; exact Algebra.subset_adjoin hx
        exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (hxR)
      · rintro _ ⟨y, -, rfl⟩
        exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_baseChange_of_mem (Or.inl ⟨y, rfl⟩)
      · rintro _ hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_baseChange_of_mem (Or.inr rfl)
  rw [e]
  exact ⟨hFfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.baseChange_isNoetherian (b : A →+* A') (hb : b.Smooth) (φ : FractionRing A →+* FractionRing A')
    (hφb : ∀ x, φ (algebraMap A (FractionRing A) x) = algebraMap A' (FractionRing A') (b x))
    (hφ : ∀ c : k, φ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
    (a : A') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hRf : Algebra.FiniteType k R)
    (hA : ∀ x : A, single 0 (algebraMap A (FractionRing A) x) ∈ R) :
    IsNoetherianRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap A' (FractionRing A')) ∪
      {(algebraMap A' (FractionRing A') a)⁻¹}) R) := by
  have := (Subalgebra.fg_iff_finiteType _).1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.baseChange_fg b hb φ hφb hφ a R hRf hA)
  exact Algebra.FiniteType.isNoetherianRing k _

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.HomogeneousCenters
