import Mathlib
universe u_1 u_2

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BirationalHeight

open Polynomial

theorem height_succ_le_comap {S : Type u_1} {B : Type u_2} [CommRing S] [CommRing B] (g : S →+* B) :
    Function.Surjective g → ∀ (J : Ideal S) [hJp : J.IsPrime], J < RingHom.ker g →
      ∀ (Q : Ideal B) [hQ : Q.IsPrime], Q.height + 1 ≤ (Q.comap g).height := by
  intro hg J hJp hJ Q hQ
  let φ : PrimeSpectrum B → PrimeSpectrum S := fun x => ⟨x.asIdeal.comap g, inferInstance⟩
  have hφ : StrictMono φ := by
    intro x y hxy
    refine lt_of_le_of_ne (Ideal.comap_mono hxy.le) ?_
    intro h
    have h' : x.asIdeal.comap g = y.asIdeal.comap g := congrArg PrimeSpectrum.asIdeal h
    have : x.asIdeal = y.asIdeal := by
      rw [← Ideal.map_comap_of_surjective g hg x.asIdeal, ← Ideal.map_comap_of_surjective g hg y.asIdeal, h']
    exact hxy.ne (PrimeSpectrum.ext this)
  let q : PrimeSpectrum B := ⟨Q, hQ⟩
  let P : PrimeSpectrum S := φ q
  let j : PrimeSpectrum S := ⟨J, hJp⟩
  have hQh : Q.height = Order.height q := PrimeSpectrum.height_eq_orderHeight q
  have hPh : (Q.comap g).height = Order.height P := PrimeSpectrum.height_eq_orderHeight P
  have key : ∀ n : ℕ, (n : ℕ∞) ≤ Q.height → ((n + 1 : ℕ) : ℕ∞) ≤ (Q.comap g).height := by
    intro n hn
    rw [hQh] at hn
    obtain ⟨l, hlast, hlen⟩ := Order.exists_series_of_le_height q hn
    let l' : LTSeries (PrimeSpectrum S) := l.map φ hφ
    have hhead : j < l'.head := by
      show J < (l.head).asIdeal.comap g
      refine lt_of_lt_of_le hJ ?_
      intro s hs
      show g s ∈ l.head.asIdeal
      rw [RingHom.mem_ker.1 hs]
      exact Ideal.zero_mem _
    let l'' : LTSeries (PrimeSpectrum S) := l'.cons j hhead
    have hlen'' : l''.length = n + 1 := by
      rw [RelSeries.cons_length]
      show l.length + 1 = n + 1
      rw [hlen]
    have hlast'' : l''.last = P := by
      rw [RelSeries.last_cons]
      show φ (RelSeries.last l) = P
      rw [hlast]
    rw [hPh, ← hlen'']
    exact Order.length_le_height hlast''.le
  refine ENat.forall_natCast_le_iff_le.1 ?_
  intro m hm
  rcases m with _ | n
  · simp
  · have hn : (n : ℕ∞) ≤ Q.height := by
      have : (n : ℕ∞) + 1 ≤ Q.height + 1 := by exact_mod_cast hm
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 this
    exact key n hn

theorem height_le_comap_C_add_one {R : Type u_1} [CommRing R] [IsNoetherianRing R] (P : Ideal R[X])
    [hP : P.IsPrime] : P.height ≤ (P.comap C).height + 1 := by
  set p : Ideal R := P.comap C with hp
  haveI : p.IsPrime := Ideal.comap_isPrime C P
  haveI : P.LiesOver p := by
    rw [Ideal.liesOver_iff, Ideal.under, Polynomial.algebraMap_eq]
  have h1 := Ideal.height_le_height_add_of_liesOver p P
  rw [Polynomial.algebraMap_eq] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  set I : Ideal R[X] := Ideal.map C p with hI
  have hIP : I ≤ P := by
    rw [hI, Ideal.map_le_iff_le_comap]
  set Qb : Ideal (R[X] ⧸ I) := Ideal.map (Ideal.Quotient.mk I) P with hQb
  haveI hQbp : Qb.IsPrime := by
    refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
    rw [Ideal.mk_ker]
    exact hIP
  let e : (R ⧸ p)[X] ≃+* R[X] ⧸ I := Ideal.polynomialQuotientEquivQuotientPolynomial p
  have he : ∀ r : R, e (C (Ideal.Quotient.mk p r)) = Ideal.Quotient.mk I (C r) := by
    intro r
    apply e.symm.injective
    rw [RingEquiv.symm_apply_apply]
    simp only [e]
    rw [Ideal.polynomialQuotientEquivQuotientPolynomial_symm_mk, Polynomial.map_C]
  rw [← RingEquiv.height_comap e Qb]
  set Q : Ideal (R ⧸ p)[X] := Qb.comap e with hQ
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  have hComapEqBot : Q.comap C = ⊥ := by
    rw [eq_bot_iff]
    intro d hd
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    have hd' : e (C (Ideal.Quotient.mk p r)) ∈ Qb := hd
    rw [he, hQb, Ideal.mem_quotient_iff_mem hIP] at hd'
    exact hd'
  clear_value Q
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BirationalHeight.height_le_comap_C_add_one.height_le_one_of_comap_C_eq_bot Q hComapEqBot
where
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BirationalHeight.height_le_comap_C_add_one.height_le_one_of_comap_C_eq_bot {D : Type u_1} [CommRing D] [IsDomain D] (Q : Ideal D[X]) [Q.IsPrime]
      (hComapEqBot : Q.comap C = ⊥) : Q.height ≤ 1 := by
    have hrw : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
    rw [hrw, Ideal.height_le_iff]
    intro q hq hqQ
    have hq0 : q = ⊥ := by
      by_contra hne
      let K := FractionRing D
      let M : Submonoid D[X] := Submonoid.map C (nonZeroDivisors D)
      letI : Algebra D[X] K[X] := Polynomial.algebra D K
      have : IsLocalization M K[X] := Polynomial.isLocalization (nonZeroDivisors D) K
      have hdisj : ∀ J : Ideal D[X], J ≤ Q → Disjoint (M : Set D[X]) (J : Set D[X]) := by
        intro J hJ
        rw [Set.disjoint_left]
        rintro _ ⟨d, hd, rfl⟩ hdJ
        have : d ∈ Q.comap C := hJ hdJ
        rw [hComapEqBot, Ideal.mem_bot] at this
        exact nonZeroDivisors.ne_zero hd this
      have hq'p := IsLocalization.isPrime_of_isPrime_disjoint M K[X] q hq (hdisj q hqQ.le)
      have hQ'p := IsLocalization.isPrime_of_isPrime_disjoint M K[X] Q inferInstance (hdisj Q le_rfl)
      have hqc := IsLocalization.under_map_of_isPrime_disjoint M K[X] hq (hdisj q hqQ.le)
      have hQc := IsLocalization.under_map_of_isPrime_disjoint M K[X] (inferInstance : Q.IsPrime)
        (hdisj Q le_rfl)
      have hbc := IsLocalization.under_map_of_isPrime_disjoint M K[X] (Ideal.isPrime_bot)
        (hdisj ⊥ bot_le)
      have hq'ne : Ideal.map (algebraMap D[X] K[X]) q ≠ ⊥ := by
        intro h0
        apply hne
        rw [← hqc, h0, ← Ideal.map_bot (f := algebraMap D[X] K[X]), hbc]
      have hmax : (Ideal.map (algebraMap D[X] K[X]) q).IsMaximal := Ideal.IsPrime.isMaximal hq'p hq'ne
      have hle : Ideal.map (algebraMap D[X] K[X]) q ≤ Ideal.map (algebraMap D[X] K[X]) Q :=
        Ideal.map_mono hqQ.le
      have heq := hmax.eq_of_le hQ'p.ne_top hle
      apply hqQ.ne
      rw [← hqc, ← hQc, heq]
    rw [hq0, Ideal.height_bot]
    exact zero_lt_one

theorem height_le_of_adjoin_one {A : Type u_1} {B : Type u_2} [CommRing A] [IsNoetherianRing A] [CommRing B]
    [IsDomain B] (f : A →+* B) (x : B) :
    Function.Surjective (eval₂RingHom f x) → ∀ (a c : A), f c ≠ 0 → f c * x = f a →
      ∀ (Q : Ideal B) [Q.IsPrime], Q.height ≤ (Q.comap f).height := by
  intro hs a c hc hx Q _
  set g : A[X] →+* B := eval₂RingHom f x with hg
  set p : Ideal A := RingHom.ker f with hp
  haveI : p.IsPrime := RingHom.ker_isPrime f
  set J : Ideal A[X] := Ideal.map C p with hJ
  haveI : J.IsPrime := Ideal.isPrime_map_C_of_isPrime
  have hgC : g.comp C = f := by
    ext r
    simp [hg]
  have hJle : J ≤ RingHom.ker g := by
    rw [hJ, Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.mem_ker]
    rw [hp, RingHom.mem_ker] at hr
    simp [hg, hr]
  have hmem : C c * X - C a ∈ RingHom.ker g := by
    rw [RingHom.mem_ker]
    simp [hg, hx]
  have hnot : C c * X - C a ∉ J := by
    rw [hJ, Ideal.mem_map_C_iff]
    intro h
    have h1 := h 1
    simp only [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C] at h1
    simp only [one_ne_zero, if_false, sub_zero] at h1
    rw [hp, RingHom.mem_ker] at h1
    exact hc h1
  have hlt : J < RingHom.ker g := lt_of_le_of_ne hJle (fun h => hnot (h ▸ hmem))
  have h1 := height_succ_le_comap g hs J hlt Q
  have h2 := height_le_comap_C_add_one (Q.comap g)
  rw [Ideal.comap_comap, hgC] at h2
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (h1.trans h2)

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BirationalHeight
