import Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

variable {p : ℕ} [hp : Fact p.Prime] {κ F : Type u} [Field κ] [CharP κ p] [Field F] [CharP F p] [Algebra κ F]
  {ι : Type} [Fintype ι] [DecidableEq ι] {v : Valuation F ℝ≥0} {S : Subalgebra κ F} {r : ℕ} {x : Fin r → F}

omit [CharP κ p] [CharP F p] in
theorem div_eq_mul_pow_mul_inv_pow (g h : F) (h0 : h ≠ 0) : g / h = g * h ^ (p - 1) * h⁻¹ ^ p := by
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
  rw [inv_pow, hm, Nat.add_sub_cancel, pow_succ]; field_simp

omit [CharP κ p] [CharP F p] hp in
theorem hasPBasisComponentsIn_of_le {t : ι → F} {A B : Subalgebra κ F} (h : A ≤ B) {a : F} (ha : HasPBasisComponentsIn p t A a) : HasPBasisComponentsIn p t B a := by
  obtain ⟨c, hc, e⟩ := ha; exact ⟨c, fun I => h (hc I), e⟩

omit [CharP κ p] in
theorem hasPBasisComponentsIn_monomialDenominators_of_le (hv : ∀ f ∈ S, v f ≤ 1) (hxS : ∀ i, x i ∈ S) (hx : ∀ i, x i ≠ 0)
    (hpr : ∀ i, ∀ a ∈ S, ∀ b ∈ S, (∃ y ∈ S, a * b = x i * y) → (∃ y ∈ S, a = x i * y) ∨ ∃ y ∈ S, b = x i * y)
    {t τ : ι → F} (hI : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t) (hS : PSpansWithin p (S : Set F) t) {A₂ A₁ : Subalgebra κ F} (h21 : A₂ ≤ A₁)
    (h1d : A₁ ≤ monomialDenominators v S A₂ x hx) (h1S : A₁ ≤ S) (ht : ∀ i, t i ∈ A₁) (hτ : ∀ i, τ i ∈ A₂)
    (hc : ∀ a ∈ A₂, HasPBasisComponentsIn p τ (monomialDenominators v S A₂ x hx) a) : ∀ a ∈ A₁, HasPBasisComponentsIn p t (monomialDenominators v S A₁ x hx) a := by
  classical
  have hdd : monomialDenominators v S A₂ x hx ≤ monomialDenominators v S A₁ x hx := fun f ⟨b, hb, mb, h⟩ => ⟨b, h21 hb, mb, h21 h⟩
  have hτc : ∀ a ∈ A₁, HasPBasisComponentsIn p τ (monomialDenominators v S A₁ x hx) a := fun a ha => by
    obtain ⟨b, hb, mb, h⟩ := h1d ha
    have b0 := ne_zero_of_isUnitTimesMonomial hx mb
    have := hasPBasisComponentsIn_mul_pow τ _ (hc _ (A₂.mul_mem h (A₂.pow_mem hb (p - 1)))) (inv_mem_monomialDenominators (le_monomialDenominators hb) mb)
    rw [← div_eq_mul_pow_mul_inv_pow _ _ b0, mul_div_cancel_right₀ _ b0] at this
    exact hasPBasisComponentsIn_of_le hdd this
  choose E hEd hE using fun J => hτc (pMonomial p t J) (Subalgebra.prod_mem _ fun i _ => A₁.pow_mem (ht i) _)
  choose C hCS hC using fun I => hS (pMonomial p τ I) (Subalgebra.prod_mem _ fun i _ => S.pow_mem (h1S (h21 (hτ i))) _)
  let Em : Matrix (ι → Fin p) (ι → Fin p) F := Matrix.of E
  let Cm : Matrix (ι → Fin p) (ι → Fin p) F := Matrix.of C
  have hEC : Em * Cm = 1 := by
    ext J L
    have h1 := sum_pMonomial_mul_pow_eq_sum_vecMul t τ Cm hC (E J)
    rw [← hE J] at h1
    have h2 : pMonomial p t J = ∑ I, pMonomial p t I * (fun I => if J = I then (1 : F) else 0) I ^ p := by
      rw [Finset.sum_eq_single J (fun I _ hI => by simp [Ne.symm hI, hp.out.ne_zero]) (by simp)]; simp
    have := congrFun (eq_of_sum_pMonomial_mul_pow_eq_of_isPIndependent hI _ _ (h1.symm.trans h2)) L
    rw [Matrix.one_apply, ← this]; rfl
  obtain ⟨b, hb, mb, hbE⟩ := exists_common_monomialDenominator (hx := hx) (fun z : (ι → Fin p) × (ι → Fin p) => E z.1 z.2) fun z => hEd _ _
  let G₁ : Matrix (ι → Fin p) (ι → Fin p) A₁ := Matrix.of fun J I => ⟨E J I * b, hbE (J, I)⟩
  let C₁ : Matrix (ι → Fin p) (ι → Fin p) S := Matrix.of fun I L => ⟨C I L, hCS I L⟩
  let φ : A₁ →+* F := A₁.val.toRingHom
  let ψ : S →+* F := S.val.toRingHom
  have hG : φ.mapMatrix G₁ = b • Em := by ext J I; simp [φ, G₁, Em, mul_comm]
  have hC₁ : ψ.mapMatrix C₁ = Cm := by ext I L; simp [ψ, C₁, Cm]
  have hGC : φ.mapMatrix G₁ * Cm = b • (1 : Matrix (ι → Fin p) (ι → Fin p) F) := by rw [hG, Matrix.smul_mul, hEC]
  have hδ : φ G₁.det * ψ C₁.det = b ^ Fintype.card (ι → Fin p) := by
    rw [RingHom.map_det, RingHom.map_det, hC₁, ← Matrix.det_mul, hGC, Matrix.det_smul, Matrix.det_one, mul_one]
  have mδ : IsUnitTimesMonomial v S x (φ G₁.det) := isUnitTimesMonomial_of_mul hv hxS hx hpr (h1S G₁.det.2) C₁.det.2 (hδ ▸ isUnitTimesMonomial_pow hx mb _)
  have hadj : φ G₁.det • Cm = b • φ.mapMatrix G₁.adjugate := by
    rw [RingHom.map_adjugate, RingHom.map_det, ← Matrix.one_mul Cm, ← Matrix.smul_mul, ← Matrix.adjugate_mul,
      Matrix.mul_assoc, hGC, Matrix.mul_smul, Matrix.mul_one]
  have hCd : ∀ I L, C I L ∈ monomialDenominators v S A₁ x hx := fun I L => ⟨φ G₁.det, G₁.det.2, mδ, by
    have := congrFun (congrFun hadj I) L
    simp only [Matrix.smul_apply, smul_eq_mul, Cm, Matrix.of_apply] at this
    rw [mul_comm, this]
    exact A₁.mul_mem hb (G₁.adjugate I L).2⟩
  intro a ha
  obtain ⟨c, hcd, rfl⟩ := hτc a ha
  exact ⟨Matrix.vecMul c Cm, fun L => Subalgebra.sum_mem _ fun I _ => mul_mem (hcd I) (hCd I L), sum_pMonomial_mul_pow_eq_sum_vecMul t τ Cm hC c⟩

section
omit hp [CharP κ p] [CharP F p]

def centerLocalization (v : Valuation F ℝ≥0) (A : Subalgebra κ F) : Subalgebra κ F where
  carrier := centerLocalizationSet v (A : Set F)
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    exact ⟨g * g', A.mul_mem hg hg', h * h', A.mul_mem hh hh', by rw [map_mul, h1, h1', one_mul], div_mul_div_comm _ _ _ _⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    exact ⟨g * h' + h * g', A.add_mem (A.mul_mem hg hh') (A.mul_mem hh hg'), h * h', A.mul_mem hh hh',
      by rw [map_mul, h1, h1', one_mul], div_add_div _ _ (ne_zero_of_valuation_eq_one h1) (ne_zero_of_valuation_eq_one h1')⟩
  algebraMap_mem' c := ⟨_, A.algebraMap_mem c, 1, A.one_mem, map_one v, (div_one _).symm⟩

theorem le_centerLocalization (A : Subalgebra κ F) : A ≤ centerLocalization v A := fun g hg => ⟨g, hg, 1, A.one_mem, map_one v, (div_one g).symm⟩

theorem centerLocalization_le (hinv : ∀ f ∈ S, v f = 1 → f⁻¹ ∈ S) {A : Subalgebra κ F} (h : A ≤ S) : centerLocalization v A ≤ S := by
  rintro _ ⟨g, hg, s, hs, h1, rfl⟩
  rw [div_eq_mul_inv]; exact S.mul_mem (h hg) (hinv s (h hs) h1)

theorem inv_mem_centerLocalization {A : Subalgebra κ F} {f : F} (hf : f ∈ centerLocalization v A) (h1 : v f = 1) : f⁻¹ ∈ centerLocalization v A := by
  obtain ⟨g, hg, s, hs, hs1, rfl⟩ := hf
  rw [map_div₀, hs1, div_one] at h1
  exact ⟨s, hs, g, hg, h1, inv_div _ _⟩

theorem isNoetherianRing_centerLocalization (A : Subalgebra κ F) (hA : A.FG) : IsNoetherianRing (centerLocalization v A) := by
  have : Algebra.FiniteType κ A := (Subalgebra.fg_iff_finiteType A).mp hA
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing κ A
  let M : Submonoid A :=
    { carrier := {a | v (a : F) = 1}
      mul_mem' := fun {a b} ha hb => by
        show v ((a : F) * b) = 1
        rw [map_mul, show v (a : F) = 1 from ha, show v (b : F) = 1 from hb, one_mul]
      one_mem' := map_one v }
  let i : A →+* centerLocalization v A := (Subalgebra.inclusion (le_centerLocalization A)).toRingHom
  have hu : ∀ y : M, IsUnit (i y) := fun y =>
    IsUnit.of_mul_eq_one ⟨_, inv_mem_centerLocalization (le_centerLocalization A y.1.2) y.2⟩ (Subtype.ext (mul_inv_cancel₀ (ne_zero_of_valuation_eq_one y.2)))
  have := IsLocalization.isNoetherianRing M (Localization M) inferInstance
  refine isNoetherianRing_of_surjective (Localization M) _ (IsLocalization.lift hu) ?_
  rintro ⟨_, g, hg, s, hs, h1, rfl⟩
  refine ⟨IsLocalization.mk' _ (⟨g, hg⟩ : A) (⟨⟨s, hs⟩, h1⟩ : M), ?_⟩
  rw [IsLocalization.lift_mk'_spec]
  exact Subtype.ext (by
    show g = s * (g / s)
    rw [mul_div_cancel₀ _ (ne_zero_of_valuation_eq_one h1)])

end

theorem mem_centerLocalization_of_mul_mem {t : ι → F} (hI : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t) (A' : Subalgebra κ F) (hfg : A'.FG) (hle : A' ≤ S) (ht : ∀ i, t i ∈ A')
    (hA : PSpansWithin p (A' : Set F) t) (hS : PSpansWithin p (S : Set F) t) (hv : ∀ f ∈ S, v f ≤ 1) (i : ι) (hi : v (t i) < 1)
    (h0 : t i ≠ 0) {y : F} (hy : y ∈ S) (h : t i * y ∈ centerLocalization v A') : y ∈ centerLocalization v A' := by
  obtain ⟨g, hg, h, hh, hh1, e⟩ := h
  obtain ⟨s, hs, hs1, hdiv⟩ := GaussTupleExponents.exists_valuation_eq_one_mul_eq_mul_of_fg v hI A' S hfg hle ht hA hS hv i hi
  have e1 : g = t i * (y * h) := by rw [← mul_assoc, e, div_mul_cancel₀ _ (ne_zero_of_valuation_eq_one hh1)]
  obtain ⟨z, hz, e2⟩ := hdiv g hg ⟨y * h, S.mul_mem hy (hle hh), e1⟩
  refine ⟨z, hz, s * h, A'.mul_mem hs hh, by rw [map_mul, hs1, hh1, one_mul], ?_⟩
  rw [eq_div_iff (mul_ne_zero (ne_zero_of_valuation_eq_one hs1) (ne_zero_of_valuation_eq_one hh1))]
  apply mul_left_cancel₀ h0
  rw [← e2, e1]; ring

omit [CharP κ p] [CharP F p] in
theorem ne_zero_of_isPIndependent {t : ι → F} (hI : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t) (i : ι) : t i ≠ 0 := fun h0 => by
  have := hI (fun I => if I = (fun _ => ⟨1, hp.out.one_lt⟩) then 1 else 0) (by
    rw [Finset.sum_eq_single (fun _ => ⟨1, hp.out.one_lt⟩) (fun J _ hJ => by simp [hJ, hp.out.ne_zero]) (by simp)]
    rw [show pMonomial p t (fun _ => ⟨1, hp.out.one_lt⟩) = 0 from Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]),
      zero_mul]) (fun _ => ⟨1, hp.out.one_lt⟩)
  simp at this

end Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators
