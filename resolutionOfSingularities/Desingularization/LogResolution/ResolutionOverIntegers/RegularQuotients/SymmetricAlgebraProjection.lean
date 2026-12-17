import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.SymmetricAlgebraFractionField
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.SymmetricQuotientLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ K₂ K₃ : Type u} [CommRing Λ] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂] [Field K₃] [Algebra Λ K₃]
  [FaithfulSMul Λ K₃] [Algebra K₂ K₃] [IsScalarTower Λ K₂ K₃]
  {AA₀ : Subalgebra Λ K₂} {AA : Subalgebra Λ K₃} (φ : AA₀ →ₐ[Λ] AA)
  (hmap : ∀ x : AA₀, algebraMap K₂ K₃ (x : K₂) = ((φ x : AA) : K₃))
include hmap

theorem le_comapBase_localizationAt (P : Ideal AA) [hP : P.IsPrime] : AA₀ ≤ comapBase (K := K₂) (localizationAt AA P) := fun x hx => by
  show algebraMap K₂ K₃ x ∈ localizationAt AA P
  rw [show x = ((⟨x, hx⟩ : AA₀) : K₂) from rfl, hmap]
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec ⟨P, hP, rfl⟩ (φ ⟨x, hx⟩).2

theorem dominates_comapBase_localizationAt (P : Ideal AA) [hP : P.IsPrime] :
    Dominates (comapBase (K := K₂) (localizationAt AA P)) (localizationAt AA₀ (P.comap φ)) := by
  have hloc : IsLocalSubalgebra (comapBase (K := K₂) (localizationAt AA P)) := LaurentChartExtendedIdeal.isLocalSubalgebra_comapBase (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hP)
  obtain ⟨R, ⟨hR, hd⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates hloc (le_comapBase_localizationAt φ hmap P)
  have hQ : (P.comap φ).IsPrime := Ideal.comap_isPrime _ _
  suffices e : R = localizationAt AA₀ (P.comap φ) by rw [← e]; exact hd
  refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.eq_of_mem_spec_of_isUnitIn_iff hR ⟨_, hQ, rfl⟩ fun a => ?_
  have e1 : IsUnitIn R (a : K₂) ↔ IsUnitIn (comapBase (K := K₂) (localizationAt AA P)) (a : K₂) := by
    refine ⟨fun hu => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mono hd.1 hu, fun hu => ?_⟩
    by_contra hn
    exact (hd.2 ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR a.2, hn⟩).2 hu
  rw [e1, LaurentChartExtendedIdeal.isUnitIn_comapBase_iff, hmap, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hP, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hQ, Ideal.mem_comap]

theorem isUnitIn_iff_forall_away_mem (h : AA₀) (hh0 : (h : K₂) ≠ 0) {R : Subalgebra Λ K₃} (hR : R ∈ spec AA) :
    IsUnitIn R ((φ h : AA) : K₃) ↔ ∀ a ∈ away AA₀ (h : K₂), algebraMap K₂ K₃ a ∈ R := by
  have hAR := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR
  constructor
  · intro hu a ha
    obtain ⟨n, hn⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff h.2 hh0).1 ha
    have e : algebraMap K₂ K₃ a = (((φ h : AA) : K₃))⁻¹ ^ n * ((φ ⟨_, hn⟩ : AA) : K₃) := by
      rw [← hmap, ← hmap, map_mul, map_pow, inv_pow, ← mul_assoc, inv_mul_cancel₀, one_mul]
      exact pow_ne_zero _ ((map_ne_zero _).2 hh0)
    rw [e]
    exact R.mul_mem (R.pow_mem hu.2.2 _) (hAR (φ _).2)
  · intro hall
    refine ⟨hAR (φ h).2, ?_, ?_⟩
    · rw [← hmap]; exact (map_ne_zero _).2 hh0
    · rw [← hmap, ← map_inv₀]; exact hall _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away _ _)

theorem pullToExtension_eq_spanIn (X : PointSpace Λ K₂) (J : IdealSheaf Λ K₂) (g : K₂) (hJ : ∀ R ∈ X, J R = spanIn R {g})
    (R' : Subalgebra Λ K₃) (hex : ∃ R ∈ X, Dominates (comapBase R') R) :
    pullToExtension X J R' = spanIn R' {algebraMap K₂ K₃ g} := by
  unfold pullToExtension spanIn
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩
    rw [hJ R hR] at hf
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hf
    have hr' : algebraMap K₂ K₃ (r : K₂) ∈ R' := hd.1 r.2
    refine Submodule.mem_span_singleton.2 ⟨⟨algebraMap K₂ K₃ r, hr'⟩, ?_⟩
    rw [← hr]
    show algebraMap K₂ K₃ (r : K₂) * algebraMap K₂ K₃ g = algebraMap K₂ K₃ ((r : K₂) * g)
    rw [map_mul]
  · obtain ⟨R, hR, hd⟩ := hex
    refine Submodule.span_le.2 ?_
    rintro _ rfl
    refine Submodule.subset_span ⟨g, ⟨R, hR, hd, ?_⟩, rfl⟩
    rw [hJ R hR]
    exact Submodule.subset_span rfl

theorem adjoin_eq_away (h : AA₀) (hh0 : (h : K₂) ≠ 0) {e : ℕ} (z : Fin e → AA) (w : Fin (0 + e) → K₃)
    (hw : ∀ i, w i = ((z (Fin.cast (zero_add e) i) : AA) : K₃))
    (hgen : ∀ a : AA, ∃ (k : ℕ) (q : MvPolynomial (Fin e) AA₀), φ h ^ k * a = MvPolynomial.eval₂ φ.toRingHom z q) :
    Algebra.adjoin Λ ((mapToExtensionField (K' := K₃) (away AA₀ (h : K₂)) : Set K₃) ∪ Set.range w ∪
      {x | ∃ i : Fin 0, x = (w (Fin.castAdd e i))⁻¹}) = away AA ((φ h : AA) : K₃) := by
  have hφh : ((φ h : AA) : K₃) ≠ 0 := by rw [← hmap]; exact (map_ne_zero _).2 hh0
  have hup : ∀ a ∈ away AA₀ (h : K₂), algebraMap K₂ K₃ a ∈ Algebra.adjoin Λ
      ((mapToExtensionField (K' := K₃) (away AA₀ (h : K₂)) : Set K₃) ∪ Set.range w ∪ {x | ∃ i : Fin 0, x = (w (Fin.castAdd e i))⁻¹}) :=
    fun a ha => Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)))
  apply le_antisymm
  · refine Algebra.adjoin_le (Set.union_subset (Set.union_subset ?_ ?_) ?_)
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hy
      obtain ⟨n, hn⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff h.2 hh0).1 ha
      refine (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff (φ h).2 hφh).2 ⟨n, ?_⟩
      have e : ((φ h : AA) : K₃) ^ n * IsScalarTower.toAlgHom Λ K₂ K₃ a = ((φ ⟨_, hn⟩ : AA) : K₃) := by
        rw [IsScalarTower.toAlgHom_apply, ← hmap, ← hmap, map_mul, map_pow]
      rw [e]; exact (φ _).2
    · rintro _ ⟨i, rfl⟩
      rw [hw]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away _ _ (z _).2
    · rintro _ ⟨i, _⟩; exact i.elim0
  · have hinv : (((φ h : AA) : K₃))⁻¹ ∈ Algebra.adjoin Λ
        ((mapToExtensionField (K' := K₃) (away AA₀ (h : K₂)) : Set K₃) ∪ Set.range w ∪ {x | ∃ i : Fin 0, x = (w (Fin.castAdd e i))⁻¹}) := by
      rw [← hmap, ← map_inv₀]; exact hup _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away _ _)
    refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.away_le (fun a ha => ?_) hinv
    have hpoly : ∀ q : MvPolynomial (Fin e) AA₀, ((MvPolynomial.eval₂ φ.toRingHom z q : AA) : K₃) ∈ Algebra.adjoin Λ
        ((mapToExtensionField (K' := K₃) (away AA₀ (h : K₂)) : Set K₃) ∪ Set.range w ∪ {x | ∃ i : Fin 0, x = (w (Fin.castAdd e i))⁻¹}) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.eval₂_C]
        have := hup _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away _ _ c.2)
        rwa [hmap] at this
      | add p q hp hq => rw [MvPolynomial.eval₂_add, Subalgebra.coe_add]; exact add_mem hp hq
      | mul_X p i hp =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Subalgebra.coe_mul]
        refine mul_mem hp (Algebra.subset_adjoin (Or.inl (Or.inr ⟨Fin.cast (zero_add e).symm i, ?_⟩)))
        rw [hw]; rfl
    obtain ⟨k, q, hq⟩ := hgen ⟨a, ha⟩
    have e : a = (((φ h : AA) : K₃))⁻¹ ^ k * ((MvPolynomial.eval₂ φ.toRingHom z q : AA) : K₃) := by
      rw [← hq, Subalgebra.coe_mul, Subalgebra.coe_pow, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hφh),
        one_mul]
    rw [e]
    exact mul_mem (pow_mem hinv _) (hpoly q)

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.SymmetricQuotientLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.SymmetricQuotientLocalization
universe u

theorem symmetricAlgebraProjectionIsLocallyTrivial (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : SymmetricAlgebraProjectionIsLocallyTrivial Λ := by
  intro K₂ K₃ _ _ _ _ _ _ n F₂ F₃ AA₀ AA φ g hc₂ _hX₂ hc₃ _hX₃ hφ _hgr hπ₂ hπ₃ hloc
  let _ : Algebra K₂ K₃ := (fractionFieldLift hc₂.2.1 φ hφ).toAlgebra
  have : IsScalarTower Λ K₂ K₃ := IsScalarTower.of_algebraMap_eq fun c => algebraMap_eq_fractionFieldLift_algebraMap hc₂.2.1 φ hφ c
  have hmap : ∀ x : AA₀, algebraMap K₂ K₃ (x : K₂) = ((φ x : AA) : K₃) := fractionFieldLift_coe hc₂.2.1 φ hφ
  have hX₂ := _hX₂
  have hX₃ := _hX₃
  have hup : ∀ R' ∈ F₃.X, ∃ R ∈ F₂.X, Dominates (comapBase R') R := by
    rw [hX₂, hX₃]
    rintro R' ⟨P, hP, rfl⟩
    exact ⟨_, ⟨_, Ideal.comap_isPrime _ _, rfl⟩, dominates_comapBase_localizationAt φ hmap P⟩
  refine ⟨inferInstance, inferInstance, hmap, ⟨hup, ?_⟩, ?_, fun R' hR' => ?_⟩
  · rw [hX₂, hX₃]
    rintro R ⟨Q, hQ, rfl⟩
    obtain ⟨h, e, z, hhQ, -, -, hind, hgen⟩ := hloc Q hQ
    obtain ⟨P, hP, hPQ⟩ := exists_isPrime_comap_eq φ.toRingHom Q h z hhQ hind hgen
    refine ⟨localizationAt AA P, ⟨P, hP, rfl⟩, ?_⟩
    have := dominates_comapBase_localizationAt φ hmap P
    have e2 : P.comap φ = Q := hPQ
    rwa [e2] at this
  · intro R' hR'
    have hR'' := hR'
    rw [hX₃] at hR''
    obtain ⟨P, hP, rfl⟩ := hR''
    have hQ : (P.comap φ).IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨h, e, z, hhQ, hh0deg, hzhom, hind, hgen⟩ := hloc (P.comap φ) hQ
    have hh0 : (h : K₂) ≠ 0 := fun h0 => hhQ (by rw [show h = 0 from Subtype.ext h0]; exact zero_mem _)
    have hinv : F₂.G.IsHomogeneous AA₀ := isHomogeneous_of_isCoveredByHomogeneousCharts (by rw [← hX₂]; exact F₂.inv)
    have hch := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hc₂ h.2 hh0
    have hchA := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hc₃ (φ h).2 (by rw [← hmap]; exact (map_ne_zero _).2 hh0)
    refine ⟨away AA₀ (h : K₂), 0, e, fun i => ((z (Fin.cast (zero_add e) i) : AA) : K₃), hch.1,
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties.isHomogeneous_away F₂.G hinv ⟨0, hh0deg⟩, ?_, ?_, fun i => hzhom _, ?_, ?_⟩
    · rw [hX₂, hch.2]; exact fun R hR => hR.1
    · exact (algebraicIndependent_of_eval₂_eq_zero hc₂.2.1 φ hmap z hind).comp (Fin.cast (zero_add e)) (Fin.cast_injective _)
    · rw [adjoin_eq_away φ hmap h hh0 z _ (fun _ => rfl) hgen, hchA.2]
      refine ⟨⟨P, hP, rfl⟩, (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hP _).2 fun hm => hhQ hm⟩
    · rw [adjoin_eq_away φ hmap h hh0 z _ (fun _ => rfl) hgen, hchA.2, hX₃]
      ext R''
      exact ⟨fun hR => ⟨hR.1, (isUnitIn_iff_forall_away_mem φ hmap h hh0 hR.1).1 hR.2⟩,
        fun hR => ⟨hR.1, (isUnitIn_iff_forall_away_mem φ hmap h hh0 hR.1).2 hR.2⟩⟩
  · rw [hπ₃ R' hR', pullToExtension_eq_spanIn φ hmap F₂.X (pullback F₂.X F₂.π) _ hπ₂ R' (hup R' hR'), hmap]

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
