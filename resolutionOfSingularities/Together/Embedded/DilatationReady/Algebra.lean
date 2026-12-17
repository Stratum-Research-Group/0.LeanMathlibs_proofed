import Mathlib
import Desingularization.Statements
import Desingularization.KummerCovers.MultiplicityBounds.RegularSystemOfParameters

universe u

namespace Together.Embedded.DilatationAlg

open Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

variable {R : Type u} [CommRing R]

theorem le_of_prod_pow_dvd_prod_pow [IsDomain R] {e : ℕ} (x : Fin e → R) (hp : ∀ i, Prime (x i))
    (hna : ∀ i j, i ≠ j → ¬ x i ∣ x j) {b c : Fin e → ℕ}
    (h : (∏ i, x i ^ b i) ∣ ∏ i, x i ^ c i) : b ≤ c := by
  classical
  intro i
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have h1 : x i ^ (c i + 1) ∣ ∏ j, x j ^ c j :=
    (pow_dvd_pow (x i) hlt).trans ((Finset.dvd_prod_of_mem (fun j => x j ^ b j) (Finset.mem_univ i)).trans h)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), pow_succ] at h1
  have h2 : x i ∣ ∏ j ∈ Finset.univ.erase i, x j ^ c j :=
    (mul_dvd_mul_iff_left (pow_ne_zero _ (hp i).ne_zero)).mp h1
  obtain ⟨j, hj, hdvd⟩ := ((hp i).dvd_finsetProd_iff _).mp h2
  exact hna i j (Finset.ne_of_mem_erase hj).symm ((hp i).dvd_of_dvd_pow hdvd)

theorem exists_spread_mem {A : Type u} [CommRing A] (I : Ideal A) (P : Ideal A) [P.IsPrime]
    (Rp : Type u) [CommRing Rp] [Algebra A Rp] [IsLocalization.AtPrime Rp P] (r : A)
    (hr : algebraMap A Rp r ∈ I.map (algebraMap A Rp)) :
    ∃ e ∉ P, ∀ (P' : Ideal A) [P'.IsPrime], e ∉ P' → ∀ (Rq : Type u) [CommRing Rq] [Algebra A Rq]
      [IsLocalization.AtPrime Rq P'], algebraMap A Rq r ∈ I.map (algebraMap A Rq) := by
  obtain ⟨t, ht, htr⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl Rp I r).mp hr
  refine ⟨t, ht, fun P' _ hP' Rq _ _ _ => ?_⟩
  have hu : IsUnit (algebraMap A Rq t) := IsLocalization.map_units Rq (⟨t, hP'⟩ : P'.primeCompl)
  have : algebraMap A Rq (t * r) ∈ I.map (algebraMap A Rq) := Ideal.mem_map_of_mem _ htr
  rw [map_mul] at this
  exact (Ideal.unit_mul_mem_iff_mem _ hu).mp this

def colonPow {A : Type u} [CommRing A] (F S : A) (n : ℕ) : Ideal A :=
  Submodule.comap (LinearMap.mulRight A (S ^ n)) (Ideal.span {F})

theorem mem_colonPow {A : Type u} [CommRing A] {F S a : A} {n : ℕ} :
    a ∈ colonPow F S n ↔ a * S ^ n ∈ Ideal.span {F} := Iff.rfl

theorem colonPow_mono {A : Type u} [CommRing A] (F S : A) : Monotone (colonPow F S) := by
  intro n m hnm a ha
  rw [mem_colonPow] at ha ⊢
  have : a * S ^ m = a * S ^ n * S ^ (m - n) := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hnm]
  rw [this]
  exact Ideal.mul_mem_right _ _ ha

theorem map_span_singleton_eq {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (F : A) :
    (Ideal.span {F}).map f = Ideal.span {f F} := by
  rw [Ideal.map_span, Set.image_singleton]

theorem exists_spread_sat {A : Type u} [CommRing A] [IsNoetherianRing A] (F S : A) (h : ℕ) (P : Ideal A)
    [P.IsPrime] (Rp : Type u) [CommRing Rp] [Algebra A Rp] [IsLocalization.AtPrime Rp P]
    (hC : ∀ (n : ℕ) (g : Rp), g * algebraMap A Rp S ^ n ∈ Ideal.span {algebraMap A Rp F} →
      algebraMap A Rp S ^ h * g ∈ Ideal.span {algebraMap A Rp F}) :
    ∃ e ∉ P, ∀ (P' : Ideal A) [P'.IsPrime], e ∉ P' → ∀ (Rq : Type u) [CommRing Rq] [Algebra A Rq]
      [IsLocalization.AtPrime Rq P'], ∀ (n : ℕ) (g : Rq), g * algebraMap A Rq S ^ n ∈ Ideal.span {algebraMap A Rq F} →
        algebraMap A Rq S ^ h * g ∈ Ideal.span {algebraMap A Rq F} := by
  classical
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian (R := A) (M := A)).mpr inferInstance
    ⟨colonPow F S, colonPow_mono F S⟩
  have hNle : ∀ n, colonPow F S n ≤ colonPow F S N := fun n => by
    rcases le_total n N with hn | hn
    · exact colonPow_mono F S hn
    · exact le_of_eq (hN n hn).symm
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (colonPow F S N) : (colonPow F S N).FG)
  have hgen : ∀ g ∈ G, ∃ t ∉ P, t * (S ^ h * g) ∈ Ideal.span {F} := by
    intro g hg
    have hgN : g * S ^ N ∈ Ideal.span {F} := by
      have : g ∈ colonPow F S N := hG ▸ Ideal.subset_span hg
      exact mem_colonPow.mp this
    have h1 : algebraMap A Rp g * algebraMap A Rp S ^ N ∈ Ideal.span {algebraMap A Rp F} := by
      rw [← map_pow, ← map_mul, ← map_span_singleton_eq]
      exact Ideal.mem_map_of_mem _ hgN
    have h2 := hC N _ h1
    rw [← map_pow, ← map_mul, ← map_span_singleton_eq] at h2
    obtain ⟨t, ht, htr⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl Rp _ _).mp h2
    exact ⟨t, ht, htr⟩
  choose! t ht htr using hgen
  refine ⟨∏ g ∈ G, t g, ?_, fun P' _ hP' Rq _ _ _ n g hg => ?_⟩
  · exact (P.primeCompl.prod_mem (fun g hg => ht g hg) : (∏ g ∈ G, t g) ∈ P.primeCompl)
  obtain ⟨⟨a, ⟨τ, hτ⟩⟩, rfl⟩ := IsLocalization.mk'_surjective P'.primeCompl g
  dsimp only at hg ⊢
  have hg' : algebraMap A Rq (a * S ^ n) ∈ (Ideal.span {F}).map (algebraMap A Rq) := by
    rw [map_span_singleton_eq]
    have : IsLocalization.mk' Rq a (⟨τ, hτ⟩ : P'.primeCompl) * algebraMap A Rq S ^ n * algebraMap A Rq τ ∈
        Ideal.span {algebraMap A Rq F} := Ideal.mul_mem_right _ _ hg
    rwa [mul_right_comm, IsLocalization.mk'_spec_mk, ← map_pow, ← map_mul] at this
  obtain ⟨t', ht', ht'r⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff P'.primeCompl Rq _ _).mp hg'
  have hJ : t' * a ∈ Submodule.span A (G : Set A) := by
    rw [hG]
    apply hNle n
    rw [mem_colonPow, mul_assoc]
    exact ht'r
  have hmem : ∀ x ∈ Submodule.span A (G : Set A), (∏ g ∈ G, t g) * (S ^ h * x) ∈ Ideal.span {F} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rw [← Finset.mul_prod_erase G t hx, mul_comm (t x), mul_assoc]
      exact Ideal.mul_mem_left _ _ (htr x hx)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, mul_add]; exact Ideal.add_mem _ hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, show (∏ g ∈ G, t g) * (S ^ h * (c * x)) = c * ((∏ g ∈ G, t g) * (S ^ h * x)) by ring]
      exact Ideal.mul_mem_left _ _ hx
  have h3 := Ideal.mem_map_of_mem (algebraMap A Rq) (hmem _ hJ)
  rw [map_span_singleton_eq] at h3
  have hu1 : IsUnit (algebraMap A Rq (∏ g ∈ G, t g)) := IsLocalization.map_units Rq (⟨_, hP'⟩ : P'.primeCompl)
  have hu2 : IsUnit (algebraMap A Rq t') := IsLocalization.map_units Rq (⟨t', ht'⟩ : P'.primeCompl)
  have h4 : algebraMap A Rq (S ^ h * a) ∈ Ideal.span {algebraMap A Rq F} := by
    have : algebraMap A Rq (∏ g ∈ G, t g) * algebraMap A Rq t' * algebraMap A Rq (S ^ h * a) ∈
        Ideal.span {algebraMap A Rq F} := by
      convert h3 using 1
      simp only [map_mul]
      ring
    exact (Ideal.unit_mul_mem_iff_mem _ (hu1.mul hu2)).mp this
  rw [IsLocalization.mk'_eq_mul_mk'_one, ← mul_assoc, ← map_pow, ← map_mul]
  exact Ideal.mul_mem_right _ _ h4

theorem prod_pow_pow_eq {B : Type u} [CommRing B] {e : ℕ} (x : Fin e → B) (a : Fin e → ℕ) (h : ℕ) :
    (∏ i, x i ^ a i) ^ h = ∏ i, x i ^ (h • a) i := by
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem prod_pow_dvd_prod_pow_of_le {B : Type u} [CommRing B] {e : ℕ} (x : Fin e → B) {b c : Fin e → ℕ}
    (h : b ≤ c) : (∏ i, x i ^ b i) ∣ ∏ i, x i ^ c i :=
  Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (h i)

theorem sat_of_monomial {B : Type u} [CommRing B] [IsDomain B] {e : ℕ} (x : Fin e → B)
    (hp : ∀ i, Prime (x i)) (hna : ∀ i j, i ≠ j → ¬ x i ∣ x j) (a bm : Fin e → ℕ) (h : ℕ) (hb : bm ≤ h • a)
    (ι : Option (Fin e)) (hι : ∀ j, ι = some j → a j = 0) (s F u v : B) (hu : IsUnit u) (hv : IsUnit v)
    (hs : s = u * ∏ i, x i ^ a i) (hF : F = v * (∏ i, x i ^ bm i) * ι.elim 1 x) :
    ∀ (n : ℕ) (g : B), g * s ^ n ∈ Ideal.span {F} → s ^ h * g ∈ Ideal.span {F} := by
  intro n g hg
  rw [Ideal.mem_span_singleton] at hg ⊢
  have hxs : v * (∏ i, x i ^ bm i) ∣ s ^ h := by
    rw [hs, mul_pow, prod_pow_pow_eq]
    exact mul_dvd_mul (hv.dvd.trans (isUnit_one.dvd)|>.trans (one_dvd _)) (prod_pow_dvd_prod_pow_of_le x hb)
  cases ι with
  | none =>
    rw [hF]
    simp only [Option.elim_none, mul_one]
    exact hxs.mul_right g
  | some j =>
    have hF' : F = v * (∏ i, x i ^ bm i) * x j := by rw [hF]; rfl
    have hxj : x j ∣ g * s ^ n := (Dvd.intro_left _ hF'.symm).trans hg
    rcases (hp j).dvd_or_dvd hxj with hxg | hxs'
    · obtain ⟨g', rfl⟩ := hxg
      rw [hF', show s ^ h * (x j * g') = s ^ h * x j * g' by ring]
      exact (mul_dvd_mul hxs (dvd_refl _)).mul_right g'
    · exfalso
      have h1 : x j ∣ s := (hp j).dvd_of_dvd_pow hxs'
      rw [hs] at h1
      rcases (hp j).dvd_or_dvd h1 with h2 | h2
      · exact (hp j).not_unit (isUnit_of_dvd_unit h2 hu)
      · obtain ⟨i, -, hi⟩ := ((hp j).dvd_finsetProd_iff _).mp h2
        by_cases hai : a i = 0
        · rw [hai, pow_zero] at hi
          exact (hp j).not_unit (isUnit_of_dvd_one hi)
        · have hji : x j ∣ x i := (hp j).dvd_of_dvd_pow hi
          by_cases hij : i = j
          · exact hai (hij ▸ hι j rfl)
          · exact hna j i (Ne.symm hij) hji

theorem le_of_sat_compare {O B : Type u} [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O]
    [CommRing B] [IsDomain B] [IsLocalRing B] [IsNoetherianRing B] (τ : O →+* B)
    {σ : Type*} (S₀ : Finset σ) (F : σ → O) {n' : ℕ} (F' : Fin n' → O)
    (hF' : Desingularization.IsRegularSystemOfParameters O n' F') (S' : Finset (Fin n'))
    (hassoc : Associated (∏ m ∈ S₀, F m) (∏ l ∈ S', F' l))
    {e : ℕ} (x : Fin e → B) (hx : Desingularization.IsRegularSystemOfParameters B e x) (a : Fin e → ℕ)
    (s u : B) (hu : IsUnit u) (hs : s = u * ∏ i, x i ^ a i)
    (b' : Fin n' → Fin e → ℕ) (ι' : Fin n' → Option (Fin e)) (h' : ℕ) (hb' : ∀ l ∈ S', b' l ≤ h' • a)
    (hrel : ∀ l ∈ S', ∃ v : B, IsUnit v ∧ τ (F' l) = v * (∏ j, x j ^ b' l j) * (ι' l).elim 1 x)
    (h : ℕ) (hC : ∀ m ∈ S₀, ∀ (n : ℕ) (g : B), g * s ^ n ∈ Ideal.span {τ (F m)} →
      s ^ h * g ∈ Ideal.span {τ (F m)}) :
    ∀ l ∈ S', b' l ≤ h • a := by
  classical
  have hxp : ∀ i, Prime (x i) := prime_of_isRegularSystemOfParameters hx
  have hx0 : ∀ i, x i ≠ 0 := ne_zero_of_isRegularSystemOfParameters hx
  have hna : ∀ i j, i ≠ j → ¬ x i ∣ x j := fun i j hij hdvd =>
    not_mem_span_singleton_of_isRegularSystemOfParameters hx (Ne.symm hij) (Ideal.mem_span_singleton.mpr hdvd)
  have hδ0 : ∀ o : Option (Fin e), o.elim 1 x ≠ 0 := by
    intro o
    cases o with
    | none => exact one_ne_zero
    | some j => exact hx0 j
  have hτF' : ∀ l ∈ S', τ (F' l) ≠ 0 := by
    intro l hl
    obtain ⟨v, hv, hτ⟩ := hrel l hl
    rw [hτ]
    exact mul_ne_zero (mul_ne_zero hv.ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hx0 j)))
      (hδ0 _)
  have hτprod : τ (∏ m ∈ S₀, F m) ≠ 0 := by
    obtain ⟨w, hw⟩ := hassoc
    intro h0
    have : τ (∏ l ∈ S', F' l) = 0 := by rw [← hw, map_mul, h0, zero_mul]
    rw [map_prod] at this
    obtain ⟨l, hl, hl0⟩ := Finset.prod_eq_zero_iff.mp this
    exact hτF' l hl hl0
  intro l hl
  obtain ⟨v, hv, hτl⟩ := hrel l hl
  have hprime : Prime (F' l) := prime_of_isRegularSystemOfParameters hF' l
  have hdvd : F' l ∣ ∏ m ∈ S₀, F m := (Finset.dvd_prod_of_mem F' hl).trans hassoc.symm.dvd
  obtain ⟨m, hm, hdm⟩ := (hprime.dvd_finsetProd_iff _).mp hdvd
  obtain ⟨r, hr⟩ := hdm
  have hτm : τ (F m) ≠ 0 := by
    rw [map_prod] at hτprod
    exact Finset.prod_ne_zero_iff.mp hτprod m hm
  have hτr : τ r ≠ 0 := by
    intro h0
    apply hτm
    rw [hr, map_mul, h0, mul_zero]
  set δ := (ι' l).elim 1 x with hδ
  set P := ∏ j, x j ^ b' l j with hP
  have hτFm : τ (F m) = v * P * δ * τ r := by rw [hr, map_mul, hτl]
  have hdiv : P ∣ s ^ h' := by
    rw [hs, mul_pow, prod_pow_pow_eq]
    exact (prod_pow_dvd_prod_pow_of_le x (hb' l hl)).mul_left _
  obtain ⟨c, hc⟩ := hdiv
  have hvv : v * ↑hv.unit⁻¹ = 1 := hv.mul_val_inv
  have hg : δ * τ r * s ^ h' ∈ Ideal.span {τ (F m)} := by
    rw [Ideal.mem_span_singleton, hτFm, hc]
    exact ⟨↑hv.unit⁻¹ * c, by linear_combination (-(P * δ * τ r * c)) * hvv⟩
  have h2 := hC m hm h' _ hg
  rw [Ideal.mem_span_singleton, hτFm] at h2
  have h3 : v * P ∣ s ^ h := by
    have : v * P * (δ * τ r) ∣ s ^ h * (δ * τ r) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using h2
    exact (mul_dvd_mul_iff_right (mul_ne_zero (hδ0 _) hτr)).mp this
  have h4 : P ∣ ∏ i, x i ^ (h • a) i := by
    have h5 : P ∣ s ^ h := (Dvd.intro_left _ rfl).trans h3
    rw [hs, mul_pow, prod_pow_pow_eq] at h5
    exact (IsUnit.dvd_mul_left (hu.pow h)).mp h5
  exact le_of_prod_pow_dvd_prod_pow x hxp hna h4

theorem maximalIdeal_eq_span_of_data {R : Type u} [CommRing R] [IsNoetherianRing R] (p I' : Ideal R)
    [p.IsPrime] (s : R) (hsp : s ∉ p) (k h : ℕ) (hI'p : I' ≤ p) (hk : Ideal.span {s ^ k} * p ≤ I')
    {c d : ℕ} (y : Fin c → R) (t : Fin d → R) (hyt : I' = Ideal.span (Set.range y ∪ Set.range t))
    (ht : ∀ i, s ^ h * t i ∈ p * I') :
    IsLocalRing.maximalIdeal (Localization.AtPrime p) =
      Ideal.span (Set.range (fun j => algebraMap R (Localization.AtPrime p) (y j))) := by
  set L := Localization.AtPrime p
  have hm : IsLocalRing.maximalIdeal L = p.map (algebraMap R L) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal p L).symm
  have hsu : ∀ n : ℕ, IsUnit (algebraMap R L (s ^ n)) := fun n =>
    IsLocalization.map_units L (⟨s ^ n, (p.primeCompl.pow_mem hsp n)⟩ : p.primeCompl)
  have hpI : p.map (algebraMap R L) = I'.map (algebraMap R L) := by
    refine le_antisymm ?_ (Ideal.map_mono hI'p)
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ (hsu k), ← map_mul]
    exact Ideal.mem_map_of_mem _ (hk (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hr))
  have hmt : ∀ i, algebraMap R L (t i) ∈ IsLocalRing.maximalIdeal L • IsLocalRing.maximalIdeal L := by
    intro i
    rw [smul_eq_mul, ← Ideal.unit_mul_mem_iff_mem _ (hsu h), ← map_mul]
    have := Ideal.mem_map_of_mem (algebraMap R L) (ht i)
    rwa [Ideal.map_mul, ← hpI, ← hm] at this
  have hy : Ideal.span (Set.range (fun j => algebraMap R L (y j))) ≤ IsLocalRing.maximalIdeal L := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [hm]
    exact Ideal.mem_map_of_mem _ (hI'p (hyt ▸ Ideal.subset_span (Or.inl ⟨j, rfl⟩)))
  refine le_antisymm ?_ hy
  have hfg : (IsLocalRing.maximalIdeal L : Submodule L L).FG := IsNoetherian.noetherian _
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm.le ?_
  rw [hm, hpI, hyt, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨r, hr | hr, rfl⟩
  · obtain ⟨j, rfl⟩ := hr
    exact Submodule.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)
  · obtain ⟨i, rfl⟩ := hr
    have := hmt i
    rw [hm, hpI, hyt, Ideal.map_span] at this
    exact Submodule.mem_sup_right this

end Together.Embedded.DilatationAlg
