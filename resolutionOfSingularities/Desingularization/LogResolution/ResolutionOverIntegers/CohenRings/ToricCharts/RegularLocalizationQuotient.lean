import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatLocalizationQuotientRelations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPBasisChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace LocalizedQuotientPresentation
open IsLocalRing

section
variable {κ : Type u} [Field κ] {O : Type u} [CommRing O] [IsLocalRing O] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

theorem monomialChar_ofAdd (Rb : Type u) [CommRing Rb] [Algebra (AddMonoidAlgebra κ Q) Rb] (q : Q) :
    FlatRelativelyPerfectRecognition.monomialChar (Q := Q) κ Rb (Multiplicative.ofAdd q) = algebraMap (AddMonoidAlgebra κ Q) Rb (AddMonoidAlgebra.single q 1) := by
  simp only [FlatRelativelyPerfectRecognition.monomialChar, MonoidHom.coe_comp, Function.comp_apply, AddMonoidAlgebra.of_apply, toAdd_ofAdd]; rfl

set_option maxHeartbeats 800000 in
theorem exists_surjective_localization_quotient_nonzeroMonomialIdeal (χ : Multiplicative Q →* O) (α : Q) (hα0 : α ≠ 0)
    (Rb : Type u) [CommRing Rb] [Algebra (AddMonoidAlgebra κ Q) Rb]
    (J : Ideal O) [IsLocalRing (O ⧸ J)] (hJ : J ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ) (Φ : Rb →+* O ⧸ J)
    (hloc1 : ∀ a, ∃ x y, IsUnit (Φ y) ∧ a * Φ y = Φ x)
    (hloc2 : ∀ x, Φ x = 0 → ∃ w, IsUnit (Φ w) ∧
      w * x ∈ Ideal.span {algebraMap (AddMonoidAlgebra κ Q) Rb (AddMonoidAlgebra.single α 1)})
    (hχ : ∀ q : Q, Φ (algebraMap (AddMonoidAlgebra κ Q) Rb (AddMonoidAlgebra.single q 1)) =
      Ideal.Quotient.mk J (χ (Multiplicative.ofAdd q))) :
    ∃ π : Localization.AtPrime ((maximalIdeal (O ⧸ J)).comap Φ) →+* O ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ,
      Function.Surjective π ∧
      RingHom.ker π = (FlatRelativelyPerfectRecognition.nonzeroChartIdeal (FlatRelativelyPerfectRecognition.monomialChar (Q := Q) κ Rb)).map (algebraMap Rb _) ∧
      ∀ x : Rb, π (algebraMap Rb _ x) = Ideal.Quotient.factor hJ (Φ x) := by
  classical
  set z := (maximalIdeal (O ⧸ J)).comap Φ with hz
  set S := Localization.AtPrime z
  have hunit : ∀ y : z.primeCompl, IsUnit (Φ y) := by
    intro y
    by_contra h
    exact y.2 (Ideal.mem_comap.mpr ((mem_maximalIdeal _).mpr h))
  let Ψ : S →+* O ⧸ J := IsLocalization.lift (M := z.primeCompl) hunit
  have hΨ : ∀ x, Ψ (algebraMap Rb S x) = Φ x := fun x => IsLocalization.lift_eq hunit x
  have hΨsurj : Function.Surjective Ψ := by
    intro a
    obtain ⟨x, y, hy, hxy⟩ := hloc1 a
    have hyz : y ∈ z.primeCompl := fun h => (mem_maximalIdeal _).mp (Ideal.mem_comap.mp h) hy
    refine ⟨IsLocalization.mk' S x ⟨y, hyz⟩, ?_⟩
    rw [IsLocalization.lift_mk'_spec]
    rw [mul_comm]; exact hxy.symm
  set I := (FlatRelativelyPerfectRecognition.nonzeroChartIdeal (FlatRelativelyPerfectRecognition.monomialChar (Q := Q) κ Rb)).map (algebraMap Rb S) with hI
  have hαI : algebraMap (AddMonoidAlgebra κ Q) Rb (AddMonoidAlgebra.single α 1) ∈ FlatRelativelyPerfectRecognition.nonzeroChartIdeal (FlatRelativelyPerfectRecognition.monomialChar (Q := Q) κ Rb) := by
    rw [← monomialChar_ofAdd]; exact Ideal.subset_span ⟨⟨α, hα0⟩, rfl⟩
  have hkerΨ : RingHom.ker Ψ ≤ I := by
    intro x hx
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective z.primeCompl x
    rw [RingHom.mem_ker] at hx
    have hb : Φ b = 0 := by
      have := (IsLocalization.lift_mk'_spec (M := z.primeCompl) (S := S) hunit b 0 t).mp hx
      rw [mul_zero] at this; exact this
    obtain ⟨w, hw, hwb⟩ := hloc2 b hb
    have hwz : w ∈ z.primeCompl := fun h => (mem_maximalIdeal _).mp (Ideal.mem_comap.mp h) hw
    rw [hI, IsLocalization.mk'_mem_map_algebraMap_iff]
    refine ⟨w, hwz, ?_⟩
    exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hαI)) hwb
  let π : S →+* O ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ := (Ideal.Quotient.factor hJ).comp Ψ
  have hπ : ∀ x, π (algebraMap Rb S x) = Ideal.Quotient.factor hJ (Φ x) := fun x => by
    simp only [π, RingHom.comp_apply, hΨ]
  have hfsurj : Function.Surjective (Ideal.Quotient.factor hJ) := Ideal.Quotient.factor_surjective hJ
  refine ⟨π, hfsurj.comp hΨsurj, le_antisymm ?_ ?_, hπ⟩
  · intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨o, ho⟩ := Ideal.Quotient.mk_surjective (Ψ x)
    have hoa : o ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.factor_mk hJ, ho]; exact hx
    have hmap : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ).map (Ideal.Quotient.mk J) ≤ I.map Ψ := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rw [← hχ q, ← hΨ]
      refine Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ?_)
      rw [← monomialChar_ofAdd]; exact Ideal.subset_span ⟨⟨q, hq⟩, rfl⟩
    have h1 : Ψ x ∈ I.map Ψ := by rw [← ho]; exact hmap (Ideal.mem_map_of_mem _ hoa)
    obtain ⟨a', ha', hΨa⟩ := (Ideal.mem_map_iff_of_surjective Ψ hΨsurj).mp h1
    have h2 : x - a' ∈ I := hkerΨ (by rw [RingHom.mem_ker, map_sub, hΨa, sub_self])
    simpa using I.add_mem h2 ha'
  · rw [hI, Ideal.map_le_iff_le_comap, FlatRelativelyPerfectRecognition.nonzeroChartIdeal, Ideal.span_le]
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker]
    show π (algebraMap Rb _ (FlatRelativelyPerfectRecognition.monomialChar (Q := Q) κ Rb (Multiplicative.ofAdd q))) = 0
    rw [hπ, monomialChar_ofAdd, hχ, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.monomial_mem_nonzeroMonomialIdeal χ hq

set_option maxHeartbeats 800000 in
theorem isRegularLocalRing_localization_quotient_nonzeroChartIdeal (χ : Multiplicative Q →* O) (α : Q) (hα0 : α ≠ 0)
    (Rb : Type u) [CommRing Rb] [Algebra (AddMonoidAlgebra κ Q) Rb]
    [IsLocalRing (O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})]
    (Φ : Rb →+* O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})
    (hloc1 : ∀ a, ∃ x y, IsUnit (Φ y) ∧ a * Φ y = Φ x)
    (hloc2 : ∀ x, Φ x = 0 → ∃ w, IsUnit (Φ w) ∧
      w * x ∈ Ideal.span {algebraMap (AddMonoidAlgebra κ Q) Rb (AddMonoidAlgebra.single α 1)})
    (hχ : ∀ q : Q, Φ (algebraMap (AddMonoidAlgebra κ Q) Rb (AddMonoidAlgebra.single q 1)) =
      Ideal.Quotient.mk _ (χ (Multiplicative.ofAdd q)))
    (hreg : IsRegularLocalRing (O ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ)) {c : ℕ}
    (hd : ringKrullDim (O ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ) = ((c : ℕ∞) : WithBot ℕ∞))
    (yO : Fin c → O) (hmax : maximalIdeal O = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ ⊔ Ideal.span (Set.range yO))
    (y' : Fin c → Rb) (hy' : ∀ i, Φ (y' i) = Ideal.Quotient.mk _ (yO i)) :
    IsRegularLocalRing (Localization.AtPrime ((maximalIdeal (O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})).comap Φ) ⧸
      (FlatRelativelyPerfectRecognition.nonzeroChartIdeal (FlatRelativelyPerfectRecognition.monomialChar (Q := Q) κ Rb)).map (algebraMap Rb
        (Localization.AtPrime ((maximalIdeal (O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})).comap Φ)))) ∧
    ringKrullDim (Localization.AtPrime ((maximalIdeal (O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})).comap Φ) ⧸
      (FlatRelativelyPerfectRecognition.nonzeroChartIdeal (FlatRelativelyPerfectRecognition.monomialChar (Q := Q) κ Rb)).map (algebraMap Rb
        (Localization.AtPrime ((maximalIdeal (O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})).comap Φ)))) =
      ((c : ℕ∞) : WithBot ℕ∞) ∧
    maximalIdeal (Localization.AtPrime ((maximalIdeal (O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})).comap Φ)) =
      (FlatRelativelyPerfectRecognition.nonzeroChartIdeal (FlatRelativelyPerfectRecognition.monomialChar (Q := Q) κ Rb)).map (algebraMap Rb
        (Localization.AtPrime ((maximalIdeal (O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})).comap Φ))) ⊔
      Ideal.span (Set.range fun i => algebraMap Rb
        (Localization.AtPrime ((maximalIdeal (O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})).comap Φ)) (y' i)) := by
  classical
  have hJ : Ideal.span {χ (Multiplicative.ofAdd α)} ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.monomial_mem_nonzeroMonomialIdeal χ hα0
  obtain ⟨π, hπs, hker, hπ⟩ := exists_surjective_localization_quotient_nonzeroMonomialIdeal (κ := κ) χ α hα0 Rb _ hJ Φ hloc1 hloc2 hχ
  let e := (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hπs)
  have := hreg
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, by rw [ringKrullDim_eq_of_ringEquiv e, hd], ?_⟩
  have haa : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ ≤ maximalIdeal O := hmax ▸ le_sup_left
  have hmO : maximalIdeal (O ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ) = (maximalIdeal O).map (Ideal.Quotient.mk (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ)) := by
    refine (IsLocalRing.eq_maximalIdeal ?_).symm
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ)) Ideal.Quotient.mk_surjective
      (maximalIdeal.isMaximal O) with h | h
    · exfalso
      have h2 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ)) Ideal.Quotient.mk_surjective
        (maximalIdeal O)
      rw [h, Ideal.comap_top, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr haa] at h2
      exact (maximalIdeal.isMaximal O).ne_top h2.symm
    · exact h
  have hmS : maximalIdeal _ = (maximalIdeal (O ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ)).comap π :=
    (IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective π hπs)).symm
  have hspan : (maximalIdeal O).map (Ideal.Quotient.mk (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ)) =
      (Ideal.span (Set.range fun i => algebraMap Rb _ (y' i))).map π := by
    rw [hmax, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Ideal.map_span]
    congr 1; ext x; constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨_, ⟨i, rfl⟩, ?_⟩
      show π (algebraMap Rb _ (y' i)) = _
      rw [hπ, hy', Ideal.Quotient.factor_mk]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨_, ⟨i, rfl⟩, ?_⟩
      show _ = π (algebraMap Rb _ (y' i))
      rw [hπ, hy', Ideal.Quotient.factor_mk]
  rw [hmS, hmO, hspan, Ideal.comap_map_of_surjective π hπs, ← RingHom.ker_eq_comap_bot, hker, sup_comm]

end

section

theorem exists_mem_submonoid_mul_span_mem_of_map_mem {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    (L : Ideal R) (G : Finset R) (hG : ∀ g ∈ G, algebraMap R S g ∈ L.map (algebraMap R S)) :
    ∃ c ∈ M, ∀ x ∈ Ideal.span (G : Set R), c * x ∈ L := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨1, M.one_mem, fun x hx => by simp at hx; simp [hx]⟩
  | insert a G ha ih =>
    obtain ⟨c, hc, hcG⟩ := ih (fun g hg => hG g (Finset.mem_insert_of_mem hg))
    obtain ⟨⟨l, m⟩, hlm⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp (hG a (Finset.mem_insert_self a G))
    rw [← map_mul] at hlm
    obtain ⟨d, hd⟩ := (IsLocalization.eq_iff_exists M S).mp hlm
    refine ⟨c * (d * m), M.mul_mem hc (M.mul_mem d.2 m.2), fun x hx => ?_⟩
    rw [Finset.coe_insert, Ideal.mem_span_insert] at hx
    obtain ⟨r, y, hy, rfl⟩ := hx
    have e : c * ((d : R) * m) * (r * a + y) = (c * r) * ((d : R) * (a * m)) + ((d : R) * m) * (c * y) := by ring
    rw [e, hd]
    exact L.add_mem (L.mul_mem_left _ (L.mul_mem_left _ l.2)) (L.mul_mem_left _ (hcG y hy))

theorem exists_isUnit_mul_eq_zero_of_localization {A1 A2 B : Type*} [CommRing A1] [CommRing A2] [CommRing B] [Algebra A1 A2] (M : Submonoid A1)
    [IsLocalization M A2] (ι : A1 →+* B) (ι2 : A2 →+* B) (hι : ι2.comp (algebraMap A1 A2) = ι)
    (hloc2 : ∀ x, ι x = 0 → ∃ w, IsUnit (ι w) ∧ w * x = 0) (a : A2) (ha : ι2 a = 0) :
    ∃ w : A1, IsUnit (ι w) ∧ algebraMap A1 A2 w * a = 0 := by
  have hι' : ∀ x, ι2 (algebraMap A1 A2 x) = ι x := fun x => RingHom.congr_fun hι x
  obtain ⟨⟨x, m⟩, hx⟩ := IsLocalization.surj M a
  have h0 : ι x = 0 := by rw [← hι', ← hx, map_mul, ha, zero_mul]
  obtain ⟨w, hw, hwx⟩ := hloc2 x h0
  refine ⟨w, hw, ?_⟩
  have hu := IsLocalization.map_units A2 m
  apply hu.mul_left_injective
  show algebraMap A1 A2 w * a * algebraMap A1 A2 m = 0 * algebraMap A1 A2 m
  rw [zero_mul, mul_assoc, hx, ← map_mul, hwx, map_zero]

theorem exists_fraction_and_mul_mem_ker_comp_of_surjective {A1 A2 Rb B : Type*} [CommRing A1] [CommRing A2] [CommRing Rb] [CommRing B] [Algebra A1 A2]
    (M : Submonoid A1) [IsLocalization M A2] (ι : A1 →+* B) (ι2 : A2 →+* B) (hι : ι2.comp (algebraMap A1 A2) = ι)
    (hloc1 : ∀ a, ∃ x y, IsUnit (ι y) ∧ a * ι y = ι x) (hloc2 : ∀ x, ι x = 0 → ∃ w, IsUnit (ι w) ∧ w * x = 0)
    (θ : Rb →+* A2) (hθ : Function.Surjective θ) (K0 : Ideal Rb) (hker : RingHom.ker θ = K0) :
    (∀ a, ∃ x y, IsUnit ((ι2.comp θ) y) ∧ a * (ι2.comp θ) y = (ι2.comp θ) x) ∧
    (∀ x, (ι2.comp θ) x = 0 → ∃ w, IsUnit ((ι2.comp θ) w) ∧ w * x ∈ K0) := by
  have hι' : ∀ x, ι2 (algebraMap A1 A2 x) = ι x := fun x => RingHom.congr_fun hι x
  refine ⟨fun a => ?_, fun x hx => ?_⟩
  · obtain ⟨x, y, hy, hxy⟩ := hloc1 a
    obtain ⟨x', hx'⟩ := hθ (algebraMap A1 A2 x)
    obtain ⟨y', hy'⟩ := hθ (algebraMap A1 A2 y)
    refine ⟨x', y', ?_, ?_⟩
    · rw [RingHom.comp_apply, hy', hι']; exact hy
    · rw [RingHom.comp_apply, RingHom.comp_apply, hy', hx', hι', hι']; exact hxy
  · obtain ⟨w, hw, hwx⟩ := exists_isUnit_mul_eq_zero_of_localization M ι ι2 hι hloc2 (θ x) hx
    obtain ⟨w', hw'⟩ := hθ (algebraMap A1 A2 w)
    refine ⟨w', ?_, ?_⟩
    · rw [RingHom.comp_apply, hw', hι']; exact hw
    · rw [← hker, RingHom.mem_ker, map_mul, hw', hwx]

set_option synthInstance.maxHeartbeats 400000 in
theorem flat_localization_map_quotient_of_flat {K T : Type u} [CommRing K] [CommRing T] [Algebra K T] (z0 : Ideal T) [z0.IsPrime] (Fi : Ideal T)
    (hFz : Fi ≤ z0) (hflat : Module.Flat K (Localization.AtPrime z0 ⧸ Fi.map (algebraMap T (Localization.AtPrime z0))))
    [(z0.map (Ideal.Quotient.mk Fi)).IsPrime] :
    Module.Flat K (Localization.AtPrime (z0.map (Ideal.Quotient.mk Fi))) := by
  have hcomap : (z0.map (Ideal.Quotient.mk Fi)).comap (Ideal.Quotient.mk Fi) = z0 := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]; exact sup_eq_left.mpr hFz
  have hsub : Algebra.algebraMapSubmonoid (T ⧸ Fi) z0.primeCompl = (z0.map (Ideal.Quotient.mk Fi)).primeCompl := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩ h
      exact ht (by rw [← hcomap]; exact h)
    · intro hx
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨t, fun ht => hx (Ideal.mem_map_of_mem _ ht), rfl⟩
  have hloc : IsLocalization (z0.map (Ideal.Quotient.mk Fi)).primeCompl
      (Localization.AtPrime z0 ⧸ Fi.map (algebraMap T (Localization.AtPrime z0))) := by
    rw [← hsub]; infer_instance
  let e := IsLocalization.algEquiv (z0.map (Ideal.Quotient.mk Fi)).primeCompl
    (Localization.AtPrime (z0.map (Ideal.Quotient.mk Fi))) (Localization.AtPrime z0 ⧸ Fi.map (algebraMap T (Localization.AtPrime z0)))
  have htow : ∀ k : K, e (algebraMap K (Localization.AtPrime (z0.map (Ideal.Quotient.mk Fi))) k) =
      algebraMap K (Localization.AtPrime z0 ⧸ Fi.map (algebraMap T (Localization.AtPrime z0))) k := by
    intro k
    rw [IsScalarTower.algebraMap_apply K (T ⧸ Fi) (Localization.AtPrime (z0.map (Ideal.Quotient.mk Fi))), AlgEquiv.commutes]
    rfl
  let eL : Localization.AtPrime (z0.map (Ideal.Quotient.mk Fi)) ≃ₗ[K]
      (Localization.AtPrime z0 ⧸ Fi.map (algebraMap T (Localization.AtPrime z0))) :=
    { e.toRingEquiv with
      map_smul' := fun m x => by
        show e (m • x) = m • e x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, htow] }
  exact Module.Flat.of_linearEquiv eL

end
end LocalizedQuotientPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
