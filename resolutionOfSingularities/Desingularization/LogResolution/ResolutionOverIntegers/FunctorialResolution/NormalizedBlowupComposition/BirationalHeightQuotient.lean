import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BirationalHeight
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BirationalHeight

theorem height_le_height_map_quotient_of_forall_le {S : Type*} [CommRing S] (q0 q : Ideal S) [q0.IsPrime]
    [hq : q.IsPrime] (hall : ∀ P : Ideal S, P.IsPrime → P ≤ q → q0 ≤ P) :
    ∃ _ : (q.map (Ideal.Quotient.mk q0)).IsPrime,
      q.height ≤ (q.map (Ideal.Quotient.mk q0)).height := by
  have hmk : Function.Surjective (Ideal.Quotient.mk q0) := Ideal.Quotient.mk_surjective
  have hprime : ∀ P : Ideal S, P.IsPrime → q0 ≤ P → (P.map (Ideal.Quotient.mk q0)).IsPrime :=
    fun P hP h => Ideal.map_isPrime_of_surjective hmk (by rw [Ideal.mk_ker]; exact h)
  have hcm : ∀ P : Ideal S, q0 ≤ P → (P.map (Ideal.Quotient.mk q0)).comap (Ideal.Quotient.mk q0) = P :=
    fun P h => by
      rw [Ideal.comap_map_of_surjective' _ hmk, Ideal.mk_ker]; exact sup_eq_left.mpr h
  have hqp := hprime q hq (hall q hq le_rfl)
  refine ⟨hqp, ?_⟩
  classical
  let F : PrimeSpectrum S → PrimeSpectrum (S ⧸ q0) := fun P =>
    if h : q0 ≤ P.asIdeal then ⟨P.asIdeal.map (Ideal.Quotient.mk q0), hprime _ P.2 h⟩ else ⟨_, hqp⟩
  rw [PrimeSpectrum.height_eq_orderHeight ⟨q, hq⟩,
    PrimeSpectrum.height_eq_orderHeight ⟨_, hqp⟩, Order.height_le_iff']
  intro p hp
  have hle : ∀ i, q0 ≤ (p i).asIdeal := fun i => by
    have h := p.monotone (Fin.le_last i)
    have h2 : p (Fin.last p.length) = ⟨q, hq⟩ := hp
    rw [h2] at h
    exact hall _ (p i).2 h
  let p' : LTSeries (PrimeSpectrum (S ⧸ q0)) :=
    { length := p.length
      toFun := fun i => F (p i)
      step := fun i => by
        have h1 := hle (Fin.castSucc i)
        have h2 := hle (Fin.succ i)
        have hs : p (Fin.castSucc i) < p (Fin.succ i) := p.step i
        simp only [F, h1, h2, dite_true]
        change Ideal.map _ _ < Ideal.map _ _
        refine lt_of_le_of_ne (Ideal.map_mono hs.le) fun heq => hs.ne ?_
        ext1
        rw [← hcm _ h1, ← hcm _ h2, heq] }
  have hl : p'.last = ⟨_, hqp⟩ := by
    change F p.last = _
    simp only [F, hp, hall q hq le_rfl, dite_true]
  have := Order.length_le_height_last (p := p')
  rw [hl] at this
  exact this

theorem height_le_height_comap_of_birational_mod_prime {R S : Type*} [CommRing R] [IsNoetherianRing R] [CommRing S]
    (φ : R →+* S) (hft : φ.FiniteType) (q0 q : Ideal S) [hq0 : q0.IsPrime] [hq : q.IsPrime]
    (hall : ∀ P : Ideal S, P.IsPrime → P ≤ q → q0 ≤ P)
    (hb : ∀ s : S, ∃ a b : R, φ b ∉ q0 ∧ φ b * s - φ a ∈ q0) :
    q.height ≤ (q.comap φ).height := by
  obtain ⟨hqp, h1⟩ := height_le_height_map_quotient_of_forall_le q0 q hall
  let ψ : R →+* S ⧸ q0 := (Ideal.Quotient.mk q0).comp φ
  let _ : Algebra R (S ⧸ q0) := ψ.toAlgebra
  have hψ : ψ.FiniteType :=
    RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective) hft
  have : Algebra.FiniteType R (S ⧸ q0) := hψ
  have h2 := height_le_height_comap_of_birational (R := R) (S := S ⧸ q0) ?_ (q.map (Ideal.Quotient.mk q0))
  · refine h1.trans (h2.trans (le_of_eq ?_))
    congr 1
    change Ideal.comap ((Ideal.Quotient.mk q0).comp φ) _ = _
    rw [← Ideal.comap_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, sup_eq_left.mpr (hall q hq le_rfl)]
  · intro s
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨a, b, hb0, hab⟩ := hb s
    refine ⟨a, b, ?_, ?_⟩
    · change Ideal.Quotient.mk q0 (φ b) ≠ 0
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    · change Ideal.Quotient.mk q0 (φ b) * Ideal.Quotient.mk q0 s = Ideal.Quotient.mk q0 (φ a)
      rw [← map_mul, Ideal.Quotient.eq]
      exact hab

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BirationalHeight
