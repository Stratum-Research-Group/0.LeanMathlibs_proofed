import Desingularization.FunctorialResolution.FormalTubes.CompletionModPower
universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ChartRegularity

open AdicCompletion Desingularization.FunctorialResolution.FormalTubes

noncomputable section

section

variable {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') (t : R) (t' : R') (ht : φ t = t')

include ht in
theorem span_pow_le_comap (n : ℕ) : Ideal.span {t} ^ n ≤ (Ideal.span {t'} ^ n).comap φ := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton, ht]

def completionTruncation (n : ℕ) : ParameterCompletion R t →+* R' ⧸ Ideal.span {t'} ^ n :=
  (Ideal.quotientMap _ φ (span_pow_le_comap φ t t' ht n)).comp
    (evalₐ (Ideal.span {t}) n : ParameterCompletion R t →+* R ⧸ Ideal.span {t} ^ n)

theorem completionTruncation_mk (n : ℕ) (a : AdicCauchySequence (Ideal.span {t}) R) :
    completionTruncation φ t t' ht n (AdicCompletion.mk _ _ a) = Ideal.Quotient.mk _ (φ (a n)) := by
  simp [completionTruncation, Ideal.quotientMap_mk]

theorem completionTruncation_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {t'}) hle).comp (completionTruncation φ t t' ht n) = completionTruncation φ t t' ht m := by
  refine RingHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective (Ideal.span {t}) R x
  rw [RingHom.comp_apply, completionTruncation_mk, completionTruncation_mk]
  have hmem : a m - a n ∈ Ideal.span {t} ^ m := by
    have h := a.property hle
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
    exact h
  have hmem' : φ (a m) - φ (a n) ∈ Ideal.span {t'} ^ m := by
    rw [← map_sub]; exact span_pow_le_comap φ t t' ht m hmem
  simp only [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  exact (Ideal.Quotient.eq.mpr hmem').symm

def completionMap : ParameterCompletion R t →+* ParameterCompletion R' t' :=
  AdicCompletion.liftRingHom (Ideal.span {t'}) (completionTruncation φ t t' ht) (completionTruncation_compat φ t t' ht)

theorem completionMap_of (r : R) : completionMap φ t t' ht (of _ _ r) = of _ _ (φ r) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  simp [completionMap, completionTruncation, Ideal.quotientMap_mk]

theorem completionMap_algebraMap (r : R) :
    completionMap φ t t' ht (algebraMap R (ParameterCompletion R t) r) = algebraMap R' (ParameterCompletion R' t') (φ r) := by
  simp only [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  exact completionMap_of φ t t' ht r

theorem isUnit_one_sub_parameter_mul (w : ParameterCompletion R' t') : IsUnit (1 - algebraMap R' (ParameterCompletion R' t') t' * w) := by
  haveI := AdicCompletion.isAdicComplete_self (Ideal.span {t'}) (Submodule.fg_span_singleton t')
  have hx : algebraMap R' (ParameterCompletion R' t') t' * w ∈
      (Ideal.span {t'}).map (algebraMap R' (AdicCompletion (Ideal.span {t'}) R')) :=
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self t'))
  have hj := IsAdicComplete.le_jacobson_bot _ hx
  rw [Ideal.mem_jacobson_bot] at hj
  have h1 := hj (-1)
  rwa [mul_neg_one, neg_add_eq_sub] at h1

end

section

variable {k : Type u} [Field k] {R R' B : Type u} [CommRing R] [CommRing R'] [CommRing B] [Algebra k R]
  [Algebra k R'] [Algebra k B] (φ : R →ₐ[k] R') (t : R) (t' : R') (ht : (φ : R →+* R') t = t')

private theorem mem_span_pow_iff_evalₐ {S : Type u} [CommRing S] [IsNoetherianRing S] (s : S) (n : ℕ)
    (x : ParameterCompletion S s) :
    x ∈ Ideal.span {algebraMap S (ParameterCompletion S s) s ^ n} ↔ evalₐ (Ideal.span {s}) n x = 0 := by
  rw [adicCompletion_mem_span_pow_iff_eval_eq_zero]
  constructor
  · intro h
    rw [← AdicCompletion.factor_eval_eq_evalₐ _ _ (le_of_eq (Ideal.mul_top _)), h, _root_.map_zero]
  · intro h
    rw [← AdicCompletion.factor_evalₐ_eq_eval _ _ (le_of_eq (Ideal.mul_top _).symm), h, _root_.map_zero]

private theorem evalₐ_completionMap_eq {S S' : Type u} [CommRing S] [CommRing S'] (ψ : S →+* S') (s : S) (s' : S')
    (hs : ψ s = s') (n : ℕ) (z : ParameterCompletion S s) :
    evalₐ (Ideal.span {s'}) n (completionMap ψ s s' hs z) = completionTruncation ψ s s' hs n z := by
  simp [completionMap]

theorem mul_mem_span_pow_of_completionMap_mem [IsNoetherianRing R] [IsNoetherianRing R'] (ε : R) (hsurj : Function.Surjective φ)
    (hker : ∀ r, φ r = 0 → ε * r = 0) (z : ParameterCompletion R t) (n : ℕ)
    (h : completionMap (φ : R →+* R') t t' ht z ∈ Ideal.span {algebraMap R' (ParameterCompletion R' t') t' ^ n}) :
    algebraMap R (ParameterCompletion R t) ε * z ∈ Ideal.span {algebraMap R (ParameterCompletion R t) t ^ n} := by
  rw [mem_span_pow_iff_evalₐ]
  rw [mem_span_pow_iff_evalₐ, evalₐ_completionMap_eq] at h
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ (Ideal.span {t}) n z)
  have h2 : completionTruncation (φ : R →+* R') t t' ht n z = Ideal.Quotient.mk _ (φ r) := by
    simp only [completionTruncation, RingHom.comp_apply]
    erw [← hr, Ideal.quotientMap_mk]
  rw [h2, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← ht] at h
  obtain ⟨c', hc'⟩ := h
  obtain ⟨c, rfl⟩ := hsurj c'
  simp only [RingHom.coe_coe] at hc'
  have hk : ε * (r - t ^ n * c) = 0 := hker _ (by rw [map_sub, map_mul, map_pow, hc', sub_self])
  rw [map_mul, AlgHom.commutes, ← hr, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨ε * c, by linear_combination hk⟩

def completionAlgHom : ParameterCompletion R t →ₐ[k] ParameterCompletion R' t' :=
  { completionMap (φ : R →+* R') t t' ht with
    commutes' := fun c => by
      show completionMap (φ : R →+* R') t t' ht (algebraMap k (ParameterCompletion R t) c) = algebraMap k (ParameterCompletion R' t') c
      rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply, completionMap_of, RingHom.coe_coe,
        AlgHom.commutes] }

theorem completionAlgHom_apply (z : ParameterCompletion R t) : completionAlgHom φ t t' ht z = completionMap (φ : R →+* R') t t' ht z := rfl

variable (ε : R) (hε : φ ε = 1) (θ : B →ₐ[k] ParameterCompletion R t) (b : B) (w : ParameterCompletion R t)
  (hb : algebraMap R (ParameterCompletion R t) ε - θ b = w * algebraMap R (ParameterCompletion R t) t)

include hε hb in
theorem isUnit_completionMap_image : IsUnit (completionMap (φ : R →+* R') t t' ht (θ b)) := by
  have h1 := congrArg (completionMap (φ : R →+* R') t t' ht) hb
  rw [map_sub, map_mul, completionMap_algebraMap, completionMap_algebraMap, ht, RingHom.coe_coe, hε, map_one] at h1
  have h3 : completionMap (φ : R →+* R') t t' ht (θ b) =
      1 - algebraMap R' (ParameterCompletion R' t') t' * completionMap (φ : R →+* R') t t' ht w := by
    linear_combination -h1
  rw [h3]
  exact isUnit_one_sub_parameter_mul t' _

def awayCompletionMap (hu : IsUnit (completionMap (φ : R →+* R') t t' ht (θ b))) : Localization.Away b →ₐ[k] ParameterCompletion R' t' where
  toRingHom := IsLocalization.Away.lift b (g := (completionMap (φ : R →+* R') t t' ht).comp (θ : B →+* ParameterCompletion R t)) hu
  commutes' c := by
    show IsLocalization.Away.lift b (g := (completionMap (φ : R →+* R') t t' ht).comp (θ : B →+* ParameterCompletion R t)) hu
      (algebraMap k (Localization.Away b) c) = algebraMap k (ParameterCompletion R' t') c
    rw [IsScalarTower.algebraMap_apply k B (Localization.Away b)]
    refine (IsLocalization.Away.lift_eq b hu _).trans ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, AlgHom.commutes, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply, completionMap_of,
      RingHom.coe_coe, AlgHom.commutes]

theorem awayCompletionMap_algebraMap (hu : IsUnit (completionMap (φ : R →+* R') t t' ht (θ b))) (b₀ : B) :
    awayCompletionMap φ t t' ht θ b hu (algebraMap B _ b₀) = completionMap (φ : R →+* R') t t' ht (θ b₀) := by
  exact IsLocalization.Away.lift_eq b hu b₀

private theorem pow_sub_mul_dvd_of_dvd {A : Type u} [CommRing A] (E w T y : A) (n : ℕ) (h : T ^ n ∣ E * y) :
    ∀ j ≤ n, T ^ j ∣ (E - w * T) ^ j * y := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : T ^ (j + 1) ∣ (E - w * T) ^ j * (E * y) := Dvd.dvd.mul_left ((pow_dvd_pow T hj).trans h) _
    obtain ⟨c, hc⟩ := ih (by omega)
    have h2 : T ^ (j + 1) ∣ w * T * ((E - w * T) ^ j * y) := ⟨w * c, by rw [hc]; ring⟩
    have h3 : (E - w * T) ^ (j + 1) * y = (E - w * T) ^ j * (E * y) - w * T * ((E - w * T) ^ j * y) := by ring
    rw [h3]
    exact dvd_sub h1 h2

include hb in
theorem awayCompletionMap_bijective_mod_pow [IsNoetherianRing R] [IsNoetherianRing R'] (hsurj : Function.Surjective φ)
    (hker : ∀ r, φ r = 0 → ε * r = 0) (TB : B)
    (hθ : ∀ n : ℕ, (∀ x : ParameterCompletion R t, ∃ b₀ : B, x - θ b₀ ∈ Ideal.span {algebraMap R (ParameterCompletion R t) t ^ n}) ∧
      ∀ b₀ : B, θ b₀ ∈ Ideal.span {algebraMap R (ParameterCompletion R t) t ^ n} → b₀ ∈ Ideal.span {TB ^ n})
    (hu : IsUnit (completionMap (φ : R →+* R') t t' ht (θ b))) (n : ℕ) :
    (∀ x : ParameterCompletion R' t', ∃ b' : Localization.Away b,
      x - awayCompletionMap φ t t' ht θ b hu b' ∈ Ideal.span {algebraMap R' (ParameterCompletion R' t') t' ^ n}) ∧
    ∀ b' : Localization.Away b, awayCompletionMap φ t t' ht θ b hu b' ∈ Ideal.span {algebraMap R' (ParameterCompletion R' t') t' ^ n} →
      b' ∈ Ideal.span {algebraMap B (Localization.Away b) TB ^ n} := by
  constructor
  · intro x
    obtain ⟨r', hr'⟩ := Ideal.Quotient.mk_surjective (evalₐ (Ideal.span {t'}) n x)
    obtain ⟨r, rfl⟩ := hsurj r'
    obtain ⟨b₀, hb₀⟩ := (hθ n).1 (algebraMap R (ParameterCompletion R t) r)
    refine ⟨algebraMap B _ b₀, ?_⟩
    rw [awayCompletionMap_algebraMap]
    have e1 : x - algebraMap R' (ParameterCompletion R' t') ((φ : R →+* R') r) ∈
        Ideal.span {algebraMap R' (ParameterCompletion R' t') t' ^ n} := by
      rw [mem_span_pow_iff_evalₐ, map_sub, AlgHom.commutes, ← hr', Ideal.Quotient.algebraMap_eq, RingHom.coe_coe, sub_self]
    have e2 := Ideal.mem_map_of_mem (completionMap (φ : R →+* R') t t' ht) hb₀
    rw [Ideal.map_span, Set.image_singleton, map_pow, completionMap_algebraMap, ht, map_sub,
      completionMap_algebraMap] at e2
    have e3 := Ideal.add_mem _ e1 e2
    rwa [sub_add_sub_cancel] at e3
  · intro b' hb'
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj (Submonoid.powers b) b'
    dsimp only at hcs
    have hc : completionMap (φ : R →+* R') t t' ht (θ c) ∈
        Ideal.span {algebraMap R' (ParameterCompletion R' t') t' ^ n} := by
      rw [← awayCompletionMap_algebraMap φ t t' ht θ b hu c, ← hcs, map_mul]
      exact Ideal.mul_mem_right _ _ hb'
    have h7 := mul_mem_span_pow_of_completionMap_mem φ t t' ht ε hsurj hker (θ c) n hc
    have hθb : θ b = algebraMap R (ParameterCompletion R t) ε - w * algebraMap R (ParameterCompletion R t) t := by
      rw [← hb]; ring
    have hdiv : (algebraMap R (ParameterCompletion R t) t) ^ n ∣ θ (b ^ n * c) := by
      rw [map_mul, map_pow, hθb]
      exact pow_sub_mul_dvd_of_dvd _ _ _ _ n (Ideal.mem_span_singleton.mp h7) n le_rfl
    have hB := (hθ n).2 (b ^ n * c) (Ideal.mem_span_singleton.mpr hdiv)
    rw [Ideal.mem_span_singleton] at hB ⊢
    obtain ⟨d, hd⟩ := hB
    have hu' : IsUnit (algebraMap B (Localization.Away b) (b ^ n * (s : B))) := by
      rw [map_mul, map_pow]
      exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away b) b).pow n).mul (IsLocalization.map_units (Localization.Away b) s)
    refine (IsUnit.dvd_mul_right hu').mp ⟨algebraMap B _ d, ?_⟩
    rw [map_mul, mul_left_comm, hcs, ← map_mul, hd, map_mul, map_pow]

end

end

end Desingularization.FunctorialResolution.FormalTubes.ChartRegularity
