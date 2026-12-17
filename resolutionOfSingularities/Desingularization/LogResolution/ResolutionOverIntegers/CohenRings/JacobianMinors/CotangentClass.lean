import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LocalCoordinatesAtClosedPoint
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.Algebra.Module.SpanRankOperations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
namespace CotangentIndependence

open IsLocalRing

universe u

section
variable {A : Type u} [CommRing A] (Q : Ideal A) [Q.IsPrime]

theorem algebraMap_mem_maximalIdeal (y : A) (hy : y ∈ Q) :
    algebraMap A (Localization.AtPrime Q) y ∈ maximalIdeal (Localization.AtPrime Q) :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q y).2 hy

noncomputable def cotangentClass (y : A) (hy : y ∈ Q) : CotangentSpace (Localization.AtPrime Q) :=
  (maximalIdeal _).toCotangent ⟨_, algebraMap_mem_maximalIdeal Q y hy⟩

theorem sum_smul_cotangentClass {ι : Type*} [Fintype ι] (y : ι → A) (hy : ∀ i, y i ∈ Q) (l : ι → A) :
    ∑ i, (algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))
        (algebraMap A _ (l i))) • cotangentClass Q (y i) (hy i) =
      cotangentClass Q (∑ i, l i * y i) (Q.sum_mem fun i _ => Q.mul_mem_left _ (hy i)) := by
  simp only [cotangentClass, algebraMap_smul, ← map_smul, ← map_sum]
  congr 1
  ext
  simp [map_sum, map_mul, Algebra.smul_def]

theorem cotangentClass_eq_zero_iff (y : A) (hy : y ∈ Q) : cotangentClass Q y hy = 0 ↔ ∃ h ∉ Q, h * y ∈ Q ^ 2 := by
  rw [cotangentClass, Ideal.toCotangent_eq_zero]
  simp only
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  constructor
  · intro hm
    obtain ⟨⟨x, s⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff Q.primeCompl _).1 hm
    rw [← map_mul, IsLocalization.eq_iff_exists Q.primeCompl] at hx
    obtain ⟨c, hc⟩ := hx
    refine ⟨c * s, Q.primeCompl.mul_mem c.2 s.2, ?_⟩
    have : (c : A) * s * y = c * x := by rw [← hc]; ring
    rw [this]; exact Ideal.mul_mem_left _ _ x.2
  · rintro ⟨h, hh, hm⟩
    have hu : IsUnit (algebraMap A (Localization.AtPrime Q) h) :=
      IsLocalization.map_units _ (⟨h, hh⟩ : Q.primeCompl)
    rw [← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
    exact Ideal.mem_map_of_mem _ hm

theorem linearIndependent_cotangentClass_of_forall_mem {ι : Type*} [Fintype ι] (y : ι → A) (hy : ∀ i, y i ∈ Q)
    (hI : ∀ (l : ι → A) (h : A), h ∉ Q → h * ∑ i, l i * y i ∈ Q ^ 2 → ∀ i, l i ∈ Q) :
    LinearIndependent (ResidueField (Localization.AtPrime Q)) (fun i => cotangentClass Q (y i) (hy i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  choose r hr using fun i => IsLocalRing.residue_surjective (g i)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples Q.primeCompl Finset.univ r
  choose l hl using fun i => hb i (Finset.mem_univ i)
  have hbu : IsUnit (algebraMap A (Localization.AtPrime Q) b) := IsLocalization.map_units _ b
  have e : ∀ i, algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))
      (algebraMap A _ (l i)) = algebraMap _ (ResidueField (Localization.AtPrime Q))
        (algebraMap A (Localization.AtPrime Q) b) * g i := by
    intro i
    rw [hl i, Algebra.smul_def, map_mul, ← hr i]; rfl
  have key : ∑ i, (algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))
      (algebraMap A _ (l i))) • cotangentClass Q (y i) (hy i) = 0 := by
    simp_rw [e, mul_smul, ← Finset.smul_sum, hg, smul_zero]
  rw [sum_smul_cotangentClass, cotangentClass_eq_zero_iff] at key
  obtain ⟨h, hh, hmem⟩ := key
  have hli := hI l h hh hmem i
  have h0 : algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))
      (algebraMap A _ (l i)) = 0 := by
    rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff]
    exact algebraMap_mem_maximalIdeal Q _ hli
  have hne : algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))
      (algebraMap A (Localization.AtPrime Q) b) ≠ 0 := (hbu.map _).ne_zero
  have e2 := e i
  rw [h0] at e2
  exact (mul_eq_zero.1 e2.symm).resolve_left hne

theorem forall_mem_of_linearIndependent_cotangentClass {ι : Type*} [Fintype ι] (y : ι → A) (hy : ∀ i, y i ∈ Q)
    (hL : LinearIndependent (ResidueField (Localization.AtPrime Q)) (fun i => cotangentClass Q (y i) (hy i))) :
    ∀ (l : ι → A) (h : A), h ∉ Q → h * ∑ i, l i * y i ∈ Q ^ 2 → ∀ i, l i ∈ Q := by
  intro l h hh hm i
  have key := (cotangentClass_eq_zero_iff Q _ (Q.sum_mem fun i _ => Q.mul_mem_left (l i) (hy i))).2 ⟨h, hh, hm⟩
  rw [← sum_smul_cotangentClass Q y hy] at key
  have h0 := Fintype.linearIndependent_iff.1 hL _ key i
  rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff] at h0
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q (l i)).1 h0

end

section

theorem linearIndependent_toCotangent_of_span_eq_of_card_le {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {ι : Type*} [Fintype ι]
    (y : ι → maximalIdeal R) (hspan : Ideal.span (Set.range fun i => (y i : R)) = maximalIdeal R)
    (hcard : ((Fintype.card ι : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R) :
    LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent (y i)) := by
  have hs : Submodule.span R (Set.range y) = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hspan
  have htop : Submodule.span (ResidueField R) (Set.range fun i => (maximalIdeal R).toCotangent (y i)) = ⊤ := by
    rw [show (Set.range fun i => (maximalIdeal R).toCotangent (y i)) =
      (maximalIdeal R).toCotangent '' Set.range y from (Set.range_comp _ _)]
    exact CotangentSpace.span_image_eq_top_iff.2 hs
  apply linearIndependent_of_top_le_span_of_card_le_finrank htop.ge
  rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  have h2 := hcard.trans (ringKrullDim_le_spanFinrank_maximalIdeal R)
  exact_mod_cast h2

end

section
variable {A : Type u} [CommRing A]

theorem height_add_natCast_le_height_comap (Q : Ideal A) [Q.IsPrime] :
    ∀ (r : ℕ) (x : PrimeSpectrum (A ⧸ Q)), (r : ℕ∞) ≤ Order.height x →
      Order.height (⟨Q, inferInstance⟩ : PrimeSpectrum A) + r ≤
        Order.height (PrimeSpectrum.comap (Ideal.Quotient.mk Q) x) := by
  have hsm : StrictMono (PrimeSpectrum.comap (Ideal.Quotient.mk Q)) :=
    (show Monotone (PrimeSpectrum.comap (Ideal.Quotient.mk Q)) from
      fun a b h => Ideal.comap_mono h).strictMono_of_injective
      (PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective)
  intro r
  induction r with
  | zero =>
    intro x _
    simp only [Nat.cast_zero, add_zero]
    apply Order.height_mono
    change Q ≤ Ideal.comap (Ideal.Quotient.mk Q) x.asIdeal
    intro a ha
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact zero_mem _
  | succ r ih =>
    intro x hx
    obtain ⟨p, hlast, hlen⟩ := Order.exists_series_of_le_height x hx
    have hne : p.length ≠ 0 := by omega
    have hlt : p.eraseLast.last < x := hlast ▸ p.eraseLast_last_rel_last hne
    have hr : (r : ℕ∞) ≤ Order.height p.eraseLast.last := by
      have := Order.length_le_height_last (p := p.eraseLast)
      simp only [RelSeries.eraseLast_length] at this
      rw [hlen] at this
      exact_mod_cast this
    have h1 := ih _ hr
    have h2 := Order.height_add_one_le (hsm hlt)
    calc Order.height (⟨Q, inferInstance⟩ : PrimeSpectrum A) + ((r + 1 : ℕ) : ℕ∞)
        = (Order.height (⟨Q, inferInstance⟩ : PrimeSpectrum A) + r) + 1 := by push_cast; ring
      _ ≤ Order.height (PrimeSpectrum.comap (Ideal.Quotient.mk Q) p.eraseLast.last) + 1 := by gcongr
      _ ≤ _ := h2

theorem height_add_height_quotient_le (Q Q' : Ideal A) [Q.IsPrime] [Q'.IsPrime] (hle : Q ≤ Q') :
    haveI := Ideal.isPrime_map_quotientMk_of_isPrime hle
    Q.height + (Q'.map (Ideal.Quotient.mk Q)).height ≤ Q'.height := by
  have := Ideal.isPrime_map_quotientMk_of_isPrime hle
  let x : PrimeSpectrum (A ⧸ Q) := ⟨Q'.map (Ideal.Quotient.mk Q), inferInstance⟩
  have hx : PrimeSpectrum.comap (Ideal.Quotient.mk Q) x = ⟨Q', inferInstance⟩ := by
    ext1
    change Ideal.comap _ (Ideal.map _ Q') = Q'
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact sup_eq_left.2 hle
  have e1 : Q.height = Order.height (⟨Q, inferInstance⟩ : PrimeSpectrum A) :=
    PrimeSpectrum.height_eq_orderHeight ⟨Q, inferInstance⟩
  have e2 : (Q'.map (Ideal.Quotient.mk Q)).height = Order.height x :=
    PrimeSpectrum.height_eq_orderHeight x
  have e3 : Q'.height = Order.height (⟨Q', inferInstance⟩ : PrimeSpectrum A) :=
    PrimeSpectrum.height_eq_orderHeight ⟨Q', inferInstance⟩
  rw [e1, e2, e3, ← hx]
  cases hh : Order.height x with
  | top =>
    rw [add_top, top_le_iff]
    refine ENat.eq_top_iff_forall_ge.2 fun n => ?_
    exact le_trans le_add_self (height_add_natCast_le_height_comap Q n x (by rw [hh]; exact le_top))
  | coe r => exact height_add_natCast_le_height_comap Q r x (le_of_eq hh.symm)

end

end CotangentIndependence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
