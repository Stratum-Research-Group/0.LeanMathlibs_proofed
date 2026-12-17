import Mathlib
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HeightOneValuation

universe u
namespace Desingularization.SemistableReduction.LevelSubrings.HeightOneLocalization

section
variable {T S : Type u} [CommRing T] [CommRing S] [Algebra T S] [Algebra.HasGoingDown T S]

theorem under_mem_minimalPrimes_span_singleton (P : Ideal S) [P.IsPrime] (f : T) (hP : P ∈ (Ideal.span {algebraMap T S f}).minimalPrimes) :
    P.under T ∈ (Ideal.span {f}).minimalPrimes := by
  refine ⟨⟨inferInstance, ?_⟩, fun q hq hle => ?_⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    show algebraMap T S f ∈ P
    exact hP.1.2 (Ideal.mem_span_singleton_self _)
  · haveI := hq.1
    obtain ⟨Q, hQP, hQ, hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := q) (q := P.under T) P hle
    have hfQ : Ideal.span {algebraMap T S f} ≤ Q := by
      rw [Ideal.span_singleton_le_iff_mem]
      have : f ∈ Q.under T := by rw [← hlo.over]; exact hq.2 (Ideal.mem_span_singleton_self _)
      exact this
    have h := hP.2 ⟨hQ, hfQ⟩ hQP
    rw [hlo.over]
    exact Ideal.comap_mono h

theorem height_under_le_one [IsDomain T] [IsDomain S] (hinj : Function.Injective (algebraMap T S)) (P : Ideal S) [P.IsPrime]
    (h : P.height ≤ 1) : (P.under T).height ≤ 1 := by
  have h' : P.height ≤ ((1 : ℕ) : ℕ∞) := h
  show (P.under T).height ≤ ((1 : ℕ) : ℕ∞)
  rw [Ideal.height_le_iff] at h' ⊢
  intro q hq hlt
  obtain ⟨Q, hQP, hQ, hlo⟩ := Ideal.exists_ideal_lt_liesOver_of_lt (p := q) (q := P.under T) P hlt
  have hQ0 : Q.height < ((1 : ℕ) : ℕ∞) := h' Q hQ hQP
  have hQb : Q = ⊥ := by
    rw [← Ideal.height_eq_zero_iff_eq_bot]
    exact ENat.lt_one_iff_eq_zero.mp hQ0
  have hqb : q = ⊥ := by
    rw [hlo.over, hQb]
    exact (RingHom.injective_iff_ker_eq_bot _).mp hinj
  rw [hqb, Ideal.height_bot]
  exact zero_lt_one
end

theorem not_height_le_one_of_ne_bot_of_lt {T : Type u} [CommRing T] [IsDomain T] {Q P : Ideal T} [Q.IsPrime] [P.IsPrime] (hQ : Q ≠ ⊥) (hQP : Q < P) :
    ¬ P.height ≤ 1 := by
  intro h
  have h' : P.height ≤ ((1 : ℕ) : ℕ∞) := h
  rw [Ideal.height_le_iff] at h'
  have hQ0 : Q.height < ((1 : ℕ) : ℕ∞) := h' Q inferInstance hQP
  exact hQ (Ideal.height_eq_zero_iff_eq_bot.mp (ENat.lt_one_iff_eq_zero.mp hQ0))

theorem height_le_one_of_forall_lt_eq_bot {T : Type u} [CommRing T] [IsDomain T] {P : Ideal T} [P.IsPrime]
    (h : ∀ Q : Ideal T, Q.IsPrime → Q < P → Q = ⊥) : P.height ≤ 1 := by
  show P.height ≤ ((1 : ℕ) : ℕ∞)
  rw [Ideal.height_le_iff]
  intro Q hQ hlt
  rw [h Q hQ hlt, Ideal.height_bot]
  exact zero_lt_one

structure GoingDownNoetherianDomain (S : Type u) [CommRing S] where
  T : Type u
  [instCommRingBaseRing : CommRing T]
  [dom : IsDomain T]
  [noeth : IsNoetherianRing T]
  [instAlgebraBaseRing : Algebra T S]
  [gd : Algebra.HasGoingDown T S]
  inj : Function.Injective (algebraMap T S)

attribute [instance] GoingDownNoetherianDomain.instCommRingBaseRing GoingDownNoetherianDomain.dom GoingDownNoetherianDomain.noeth GoingDownNoetherianDomain.instAlgebraBaseRing GoingDownNoetherianDomain.gd

theorem height_le_one_of_forall_exists_goingDownNoetherianDomain {S : Type u} [CommRing S] [IsDomain S]
    (H : ∀ a b c : S, ∃ l : GoingDownNoetherianDomain S, a ∈ Set.range (algebraMap l.T S) ∧ b ∈ Set.range (algebraMap l.T S) ∧ c ∈ Set.range (algebraMap l.T S))
    (f : S) (P : Ideal S) (hP : P ∈ (Ideal.span {f}).minimalPrimes) : P.height ≤ 1 := by
  haveI := hP.1.1
  refine height_le_one_of_forall_lt_eq_bot fun Q hQ hlt => ?_
  by_contra hQb
  obtain ⟨y, hyQ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQb
  obtain ⟨z, hzP, hzQ⟩ := Set.exists_of_ssubset hlt
  obtain ⟨l, ⟨f', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := H f y z
  have hmin := under_mem_minimalPrimes_span_singleton P f' hP
  have h1 : (P.under l.T).height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
  refine not_height_le_one_of_ne_bot_of_lt (Q := Q.under l.T) (P := P.under l.T) ?_ ?_ h1
  · intro hb
    have : y' ∈ Q.under l.T := hyQ
    rw [hb, Ideal.mem_bot] at this
    exact hy0 (by rw [this, map_zero])
  · refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun he => hzQ ?_
    have : z' ∈ P.under l.T := hzP
    rw [← he] at this
    exact this

theorem exists_mul_eq_or_inv_mul_eq_of_height_le_one {T F : Type u} [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsIntegrallyClosed T] [Field F] [Algebra T F]
    [IsFractionRing T F] (q : Ideal T) [q.IsPrime] (hh : q.height ≤ 1) (hq : q ≠ ⊥) (x : F) :
    ∃ a b : T, b ∉ q ∧ (x * algebraMap T F b = algebraMap T F a ∨ x⁻¹ * algebraMap T F b = algebraMap T F a) := by
  have h1 : q.height = 1 := by
    refine le_antisymm hh ?_
    rw [ENat.one_le_iff_ne_zero]
    exact fun h => hq (Ideal.height_eq_zero_iff_eq_bot.mp h)
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq
  obtain ⟨v, -, -, -, hv⟩ := EventuallyDvdUniformizerOfVertexValuations.exists_valuation_of_height_eq_one (F := F) q h1 t ht ht0 (1 / 2) (by norm_num) (by
    rw [div_lt_one (by norm_num)]; norm_num)
  rcases le_total (v x) 1 with h | h
  · obtain ⟨a, b, hb, e⟩ := hv x h
    exact ⟨a, b, hb, Or.inl e⟩
  · have : v x⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h
    obtain ⟨a, b, hb, e⟩ := hv _ this
    exact ⟨a, b, hb, Or.inr e⟩

theorem exists_mul_pow_eq_mul_of_height_le_one {S : Type u} [CommRing S] [IsDomain S] (P : Ideal S) [P.IsPrime] (hh : P.height ≤ 1) (a w : S) (ha : a ≠ 0)
    (hw : w ∈ P) : ∃ (n : ℕ) (s u : S), s ∉ P ∧ s * w ^ n = a * u := by
  by_contra hcon
  have hdis : Disjoint ((Ideal.span {a} : Ideal S) : Set S) ((P.primeCompl ⊔ Submonoid.powers w : Submonoid S) : Set S) := by
    rw [Set.disjoint_left]
    intro x hx hxM
    obtain ⟨s, hs, z, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hxM
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hx
    exact hcon ⟨n, s, u, hs, by rw [← hu, mul_comm]⟩
  obtain ⟨Q, hQ, haQ, hQM⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
  rw [Set.disjoint_left] at hQM
  have hQP : Q ≤ P := by
    intro x hx
    by_contra hxP
    exact hQM hx ((le_sup_left : P.primeCompl ≤ _) hxP)
  have hwQ : w ∉ Q := fun h => hQM h ((le_sup_right : Submonoid.powers w ≤ _) (Submonoid.mem_powers w))
  have hlt : Q < P := lt_of_le_of_ne hQP fun he => hwQ (he ▸ hw)
  have hQb : Q ≠ ⊥ := by
    intro hb
    have : a ∈ Q := haQ (Ideal.mem_span_singleton_self a)
    rw [hb, Ideal.mem_bot] at this
    exact ha this
  exact not_height_le_one_of_ne_bot_of_lt hQb hlt hh

theorem exists_height_eq_one_under_eq_of_hasGoingDown {T S : Type u} [CommRing T] [IsDomain T] [CommRing S] [IsDomain S] [IsLocalRing S] [Algebra T S]
    [Algebra.HasGoingDown T S] (hinj : Function.Injective (algebraMap T S)) (hloc : ∀ t : T, IsUnit (algebraMap T S t) → IsUnit t)
    (hPIT : ∀ f : S, f ≠ 0 → ∀ P ∈ (Ideal.span {f}).minimalPrimes, P.height ≤ 1)
    (q : Ideal T) [q.IsPrime] (hq : q.height = 1) : ∃ P : Ideal S, P.IsPrime ∧ P.height = 1 ∧ P.under T = q := by
  have hqb : q ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hq
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hqb
  have hle : q ≤ (IsLocalRing.maximalIdeal S).under T := by
    intro t ht
    show algebraMap T S t ∈ IsLocalRing.maximalIdeal S
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (Ideal.IsPrime.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem q ht (hloc t hu))
  obtain ⟨P', -, hP', hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := q) (q := (IsLocalRing.maximalIdeal S).under T)
    (IsLocalRing.maximalIdeal S) hle
  have hfP' : Ideal.span {algebraMap T S f} ≤ P' := by
    rw [Ideal.span_singleton_le_iff_mem]
    have : f ∈ P'.under T := by rw [← hlo.over]; exact hf
    exact this
  obtain ⟨P, hP, hPP'⟩ := Ideal.exists_minimalPrimes_le hfP'
  haveI := hP.1.1
  have hf0' : algebraMap T S f ≠ 0 := fun h => hf0 (hinj (by rw [h, map_zero]))
  have hfP : algebraMap T S f ∈ P := hP.1.2 (Ideal.mem_span_singleton_self _)
  refine ⟨P, hP.1.1, le_antisymm (hPIT _ hf0' P hP) ?_, ?_⟩
  · rw [ENat.one_le_iff_ne_zero]
    intro h
    rw [Ideal.height_eq_zero_iff_eq_bot] at h
    rw [h, Ideal.mem_bot] at hfP
    exact hf0' hfP
  · have hle' : P.under T ≤ q := by rw [hlo.over]; exact Ideal.comap_mono hPP'
    by_contra hne
    have hlt : P.under T < q := lt_of_le_of_ne hle' hne
    refine not_height_le_one_of_ne_bot_of_lt (Q := P.under T) (P := q) ?_ hlt hq.le
    intro hb
    have : f ∈ P.under T := hfP
    rw [hb, Ideal.mem_bot] at this
    exact hf0 this

end Desingularization.SemistableReduction.LevelSubrings.HeightOneLocalization
