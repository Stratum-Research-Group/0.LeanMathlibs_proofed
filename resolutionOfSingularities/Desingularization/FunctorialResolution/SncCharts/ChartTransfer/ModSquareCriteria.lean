import Desingularization.FunctorialResolution.FormalTubes.RegularityModSquare.Transfer
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.ModuloSquare
namespace Desingularization.FunctorialResolution.SncCharts.ChartTransfer.ModSquareCriteria
universe u

open IsLocalRing nonZeroDivisors

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_iff_of_modSquare {R R' : Type u} [CommRing R] [CommRing R'] [IsLocalRing R]
    [IsLocalRing R'] [IsNoetherianRing R] [IsNoetherianRing R'] (φ : R →+* R') (x : R)
    (hx : x ∈ R⁰) (hx' : φ x ∈ R'⁰) (hxm : x ∈ maximalIdeal R) (hxm' : φ x ∈ maximalIdeal R')
    (hs : ∀ y : R', ∃ r : R, y - φ r ∈ Ideal.span {φ x ^ 2})
    (hi : ∀ r : R, φ r ∈ Ideal.span {φ x ^ 2} → r ∈ Ideal.span {x ^ 2}) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R (Ideal.span {x}) Fin.elim0 ↔ _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R' (Ideal.span {φ x}) Fin.elim0 := by
  have c2 : (Ideal.span {φ x ^ 2}).comap φ = Ideal.span {x ^ 2} := by
    refine le_antisymm (fun r hr => hi r hr) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow]
    exact Ideal.mem_span_singleton_self _
  have c1 : (Ideal.span {φ x}).comap φ = Ideal.span {x} := by
    refine le_antisymm ?_ ?_
    · intro r hr
      rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hr
      obtain ⟨c, hc⟩ := hr
      obtain ⟨g, hg⟩ := hs c
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hg
      have h3 : φ (r - g * x) ∈ Ideal.span {φ x ^ 2} := by
        rw [Ideal.mem_span_singleton']
        refine ⟨e * φ x, ?_⟩
        rw [map_sub, map_mul]
        linear_combination (φ x) * he + hc
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (hi _ h3)
      exact Ideal.mem_span_singleton'.mpr ⟨d * x + g, by linear_combination hd⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
      exact Ideal.mem_span_singleton_self _
  have hs1 : ∀ y : R', ∃ r : R, y - φ r ∈ Ideal.span {φ x} := by
    intro y
    obtain ⟨r, hr⟩ := hs y
    exact ⟨r, Ideal.mem_span_singleton.mpr
      (dvd_trans (dvd_pow_self _ two_ne_zero) (Ideal.mem_span_singleton.mp hr))⟩
  let e1 := _root_.Desingularization.FunctorialResolution.FormalTubes.RegularityModSquare.quotientEquivOfComap φ _ _ c1 hs1
  let e2 := _root_.Desingularization.FunctorialResolution.FormalTubes.RegularityModSquare.quotientEquivOfComap φ _ _ c2 hs
  have hdim : ringKrullDim R = ringKrullDim R' := by
    rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hx hxm,
      ← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hx' hxm',
      ringKrullDim_eq_of_ringEquiv e1]
  have he2 : e2 (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (φ x) := rfl
  have he2' : e2.symm (Ideal.Quotient.mk _ (φ x)) = Ideal.Quotient.mk _ x := by
    rw [← he2]; exact e2.symm_apply_apply _
  exact ⟨_root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.normalCrossings_moduloSquare R R' x (φ x) e2 hxm he2 hdim,
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.normalCrossings_moduloSquare R' R (φ x) x e2.symm hxm' he2' hdim.symm⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_atPrime_iff_of_modSquare {S S' : Type u} [CommRing S] [CommRing S'] [IsNoetherianRing S]
    [IsNoetherianRing S'] (f : S →+* S') (t : S) (ht : t ∈ S⁰) (ht' : f t ∈ S'⁰)
    (hs : ∀ x : S', ∃ s : S, x - f s ∈ Ideal.span {f t ^ 2})
    (hi : ∀ s : S, f s ∈ Ideal.span {f t ^ 2} → s ∈ Ideal.span {t ^ 2})
    (Q : Ideal S) [Q.IsPrime] (Q' : Ideal S') [Q'.IsPrime] (hQ : Q = Q'.comap f)
    (htQ : f t ∈ Q') :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q) (Ideal.span {algebraMap S (Localization.AtPrime Q) t}) Fin.elim0 ↔
      _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q') (Ideal.span {algebraMap S' (Localization.AtPrime Q') (f t)}) Fin.elim0 := by
  have memQ : ∀ s, s ∈ Q ↔ f s ∈ Q' := fun s => by rw [hQ, Ideal.mem_comap]
  let φ := Localization.localRingHom Q Q' f hQ
  have hφ : ∀ s, φ (algebraMap S (Localization.AtPrime Q) s) =
      algebraMap S' (Localization.AtPrime Q') (f s) := Localization.localRingHom_to_map Q Q' f hQ
  have cong : ∀ z z' : S', z - z' ∈ Ideal.span {f t ^ 2} →
      Ideal.Quotient.mk (Ideal.span {algebraMap S' (Localization.AtPrime Q') (f t) ^ 2})
        (algebraMap S' _ z) = Ideal.Quotient.mk _ (algebraMap S' _ z') := by
    intro z z' h
    rw [Ideal.Quotient.eq, ← map_sub]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
    exact Ideal.mem_span_singleton'.mpr ⟨algebraMap S' _ c, by rw [← hc, map_mul, map_pow]⟩
  have notQ : ∀ (w : S') (σ : S), w ∉ Q' → w - f σ ∈ Ideal.span {f t ^ 2} → σ ∉ Q := by
    intro w σ hw h hσ
    apply hw
    have h1 : w - f σ ∈ Q' := (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Q'.pow_mem_of_mem htQ 2 two_pos))) h
    have : w = (w - f σ) + f σ := by ring
    rw [this]; exact Q'.add_mem h1 ((memQ σ).mp hσ)
  rw [← hφ]
  refine _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_iff_of_modSquare φ (algebraMap S _ t) ?_ ?_ ?_ ?_ ?_ ?_
  · exact IsLocalization.nonZeroDivisors_le_comap Q.primeCompl _ ht
  · rw [hφ]; exact IsLocalization.nonZeroDivisors_le_comap Q'.primeCompl _ ht'
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q t).mpr ((memQ t).mpr htQ)
  · rw [hφ]; exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q' (f t)).mpr htQ
  · rw [hφ]
    intro y
    obtain ⟨⟨b, s', hs'⟩, hy⟩ := IsLocalization.mk'_surjective Q'.primeCompl y
    dsimp only at hy; subst hy
    obtain ⟨β, hβ⟩ := hs b
    obtain ⟨σ, hσ⟩ := hs s'
    have hσQ : σ ∈ Q.primeCompl := notQ s' σ hs' hσ
    refine ⟨IsLocalization.mk' (Localization.AtPrime Q) β (⟨σ, hσQ⟩ : Q.primeCompl), ?_⟩
    rw [← Ideal.Quotient.eq]
    have hu : IsUnit (Ideal.Quotient.mk
        (Ideal.span {algebraMap S' (Localization.AtPrime Q') (f t) ^ 2}) (algebraMap S' _ s')) :=
      (IsLocalization.map_units _ (⟨s', hs'⟩ : Q'.primeCompl)).map _
    apply hu.mul_left_cancel
    have k1 : algebraMap S' (Localization.AtPrime Q') s' *
        IsLocalization.mk' _ b (⟨s', hs'⟩ : Q'.primeCompl) = algebraMap S' _ b :=
      IsLocalization.mk'_spec' _ b ⟨s', hs'⟩
    have k2 : algebraMap S' (Localization.AtPrime Q') (f σ) *
        φ (IsLocalization.mk' _ β (⟨σ, hσQ⟩ : Q.primeCompl)) = algebraMap S' _ (f β) := by
      have k := congrArg φ
        (IsLocalization.mk'_spec' (Localization.AtPrime Q) β (⟨σ, hσQ⟩ : Q.primeCompl))
      rwa [map_mul, hφ, hφ] at k
    rw [← map_mul, k1, cong b (f β) hβ, ← k2, map_mul, cong s' (f σ) hσ]
  · rw [hφ]
    intro r hr
    obtain ⟨⟨a, σ, hσ⟩, hr'⟩ := IsLocalization.mk'_surjective Q.primeCompl r
    dsimp only at hr'; subst hr'
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hr
    obtain ⟨⟨c, u, hu⟩, hz'⟩ := IsLocalization.mk'_surjective Q'.primeCompl z
    dsimp only at hz'; subst hz'
    have k2 : algebraMap S' (Localization.AtPrime Q') (f σ) *
        φ (IsLocalization.mk' _ a (⟨σ, hσ⟩ : Q.primeCompl)) = algebraMap S' _ (f a) := by
      have k := congrArg φ
        (IsLocalization.mk'_spec' (Localization.AtPrime Q) a (⟨σ, hσ⟩ : Q.primeCompl))
      rwa [map_mul, hφ, hφ] at k
    have ku : algebraMap S' (Localization.AtPrime Q') u *
        IsLocalization.mk' _ c (⟨u, hu⟩ : Q'.primeCompl) = algebraMap S' _ c :=
      IsLocalization.mk'_spec' _ c ⟨u, hu⟩
    have e : algebraMap S' (Localization.AtPrime Q') (f a * u) =
        algebraMap S' _ (f t ^ 2 * c * f σ) := by
      simp only [map_mul, map_pow]
      linear_combination (-(algebraMap S' (Localization.AtPrime Q') u)) * k2
        - (algebraMap S' (Localization.AtPrime Q') u * algebraMap S' _ (f σ)) * hz
        + (algebraMap S' (Localization.AtPrime Q') (f t) ^ 2 * algebraMap S' _ (f σ)) * ku
    obtain ⟨w, hw'⟩ := (IsLocalization.eq_iff_exists Q'.primeCompl _).mp e
    have h1 : (w : S') * u * f a ∈ Ideal.span {f t ^ 2} :=
      Ideal.mem_span_singleton'.mpr ⟨w * c * f σ, by linear_combination (-1 : S') * hw'⟩
    obtain ⟨μ, hμ⟩ := hs (w * u)
    have hμQ : μ ∈ Q.primeCompl := notQ (w * u) μ (Q'.primeCompl.mul_mem w.2 hu) hμ
    have h2 : f (μ * a) ∈ Ideal.span {f t ^ 2} := by
      have : f (μ * a) = w * u * f a - (w * u - f μ) * f a := by rw [map_mul]; ring
      rw [this]; exact Ideal.sub_mem _ h1 (Ideal.mul_mem_right _ _ hμ)
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp (hi _ h2)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hU : IsUnit (Ideal.Quotient.mk
        (Ideal.span {algebraMap S (Localization.AtPrime Q) t ^ 2}) (algebraMap S _ (μ * σ))) :=
      (IsLocalization.map_units _ (⟨μ * σ, Q.primeCompl.mul_mem hμQ hσ⟩ : Q.primeCompl)).map _
    apply hU.mul_left_cancel
    rw [mul_zero, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    refine ⟨algebraMap S _ g, ?_⟩
    have ks : algebraMap S (Localization.AtPrime Q) σ *
        IsLocalization.mk' _ a (⟨σ, hσ⟩ : Q.primeCompl) = algebraMap S _ a :=
      IsLocalization.mk'_spec' _ a ⟨σ, hσ⟩
    have hg' := congrArg (algebraMap S (Localization.AtPrime Q)) hg
    simp only [map_mul, map_pow] at hg' ⊢
    linear_combination hg' - algebraMap S (Localization.AtPrime Q) μ * ks

end

end Desingularization.FunctorialResolution.SncCharts.ChartTransfer.ModSquareCriteria
