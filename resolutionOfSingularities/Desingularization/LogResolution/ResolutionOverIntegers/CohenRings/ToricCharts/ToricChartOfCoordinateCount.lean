import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.DifferentialBasisModP
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace RecentredToricChart
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u w

theorem exists_toricChart_of_numCoordinates_eq {p r c c' : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S] (h : c = c')
    (T : ToricChart p Q c S) : ∃ T2 : ToricChart p Q c' S, T2.χ = T.χ ∧ T2.α = T.α ∧ T2.g = T.g ∧
      ∀ j, T2.y j = T.y (Fin.cast h.symm j) := by
  subst h
  exact ⟨T, rfl, rfl, rfl, fun _ => rfl⟩

theorem definingElement_eq_of_eq {p r c c' : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S] (T : ToricChart p Q c S)
    (T2 : ToricChart p Q c' S) (h1 : T2.χ = T.χ) (h2 : T2.α = T.α) (h3 : T2.g = T.g) : T2.definingElement = T.definingElement := by
  unfold ToricChart.definingElement ToricChart.interiorCharacter
  rw [h1, h2, h3]

theorem exists_toricFChartOf_of_definingElement_eq {p r r' c c' : ℕ} {Q₁ : AddSubmonoid (Fin r → ℤ)} {Q₂ : AddSubmonoid (Fin r' → ℤ)} {S : Type w}
    [CommRing S] {R : Type u} [CommRing R] (T₁ : ToricChart p Q₁ c S) (T₂ : ToricChart p Q₂ c' S) (I₁ I₂ : Ideal R)
    (O₁ : ToricFChartOf T₁ R I₁) (hFF : T₁.definingElement = T₂.definingElement) (v : Sˣ) (hv : T₂.interiorCharacter = T₁.interiorCharacter * v) (hI : I₂ = I₁)
    (hch : ∀ q : Q₂, ∃ x : R, O₁.ι x = Ideal.Quotient.mk _ (T₂.χ (Multiplicative.ofAdd q))) :
    ∃ O₂ : ToricFChartOf T₂ R I₂, ∀ x, O₂.ι x =
      Ideal.quotEquivOfEq (congrArg (fun a => Ideal.span ({a} : Set S)) hFF) (O₁.ι x) := by
  set eqv := Ideal.quotEquivOfEq (congrArg (fun a => Ideal.span ({a} : Set S)) hFF) with heqv
  have hmk : ∀ s : S, eqv (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ s := fun s => rfl
  have key1 : ∀ m : ℕ, ∀ z : S, T₁.interiorCharacter ^ m * z = T₂.interiorCharacter ^ m * (((v⁻¹ : Sˣ) : S) ^ m * z) := by
    intro m z
    rw [hv, mul_pow, ← mul_assoc, mul_assoc (T₁.interiorCharacter ^ m), ← mul_pow, Units.mul_inv, one_pow, mul_one]
  have key2 : ∀ m : ℕ, ∀ z : S, T₂.interiorCharacter ^ m * z = T₁.interiorCharacter ^ m * ((v : S) ^ m * z) := by
    intro m z
    rw [hv, mul_pow, mul_assoc]
  subst hI
  refine ⟨{ ι := eqv.toRingHom.comp O₁.ι, hπ := ?_, modπ := ?_, ch0 := ?_ }, fun x => rfl⟩
  · rw [← Ideal.map_map, O₁.hπ, Ideal.map_span, Set.image_singleton]
    show Ideal.span {eqv (Ideal.Quotient.mk _ T₁.interiorCharacter)} = _
    rw [hmk, hv, map_mul, Ideal.span_singleton_mul_right_unit ((Units.isUnit v).map _)]
  · intro m
    refine ⟨fun s => ?_, fun x hx => ?_⟩
    · obtain ⟨x, z, h⟩ := (O₁.modπ m).1 s
      refine ⟨x, ((v⁻¹ : Sˣ) : S) ^ m * z, ?_⟩
      have h2 := congrArg eqv h
      rw [map_sub, hmk, hmk, key1] at h2
      exact h2
    · obtain ⟨z, hz⟩ := hx
      refine (O₁.modπ m).2 x ⟨(v : S) ^ m * z, ?_⟩
      apply eqv.injective
      rw [hmk, ← key2]
      exact hz
  · intro q
    obtain ⟨x, hx⟩ := hch q
    exact ⟨x, by show eqv (O₁.ι x) = _; rw [hx, hmk]⟩

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem mul_mem_nonUnitsIn (R : Subalgebra Λ K) (a w : K) (ha : a ∈ nonUnitsIn R) (hw : w ∈ R) (hw0 : w ≠ 0) :
    a * w ∈ nonUnitsIn R := by
  refine ⟨R.mul_mem ha.1 hw, fun hU => ha.2 ⟨ha.1, left_ne_zero_of_mul hU.2.1, ?_⟩⟩
  have : a⁻¹ = w * (a * w)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_comm w, mul_assoc, mul_inv_cancel₀ hw0, mul_one]
  rw [this]
  exact R.mul_mem hw hU.2.2

theorem le_localizationAt (A : Subalgebra Λ K) (P : Ideal A) : A ≤ localizationAt A P :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)

def unitOfMemOfInvMem (A : Subalgebra Λ K) (x : Kˣ) (h : (x : K) ∈ A ∧ (x : K)⁻¹ ∈ A) : Aˣ where
  val := ⟨x, h.1⟩
  inv := ⟨(x : K)⁻¹, h.2⟩
  val_inv := Subtype.ext (by show (x : K) * (x : K)⁻¹ = 1; exact mul_inv_cancel₀ x.ne_zero)
  inv_val := Subtype.ext (by show (x : K)⁻¹ * (x : K) = 1; exact inv_mul_cancel₀ x.ne_zero)

theorem unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  unfold unitMonomial
  rw [ToricChartCriterion.prod_zpow_add, Units.val_mul]

theorem unitMonomial_eq_recentredUnits_mul_prod (A : Subalgebra Λ K) {r rb f : ℕ} (e : Fin r → Kˣ) (pb : (Fin r → ℤ) →+ (Fin rb → ℤ))
    (σ : (Fin rb → ℤ) →+ (Fin r → ℤ)) (γ : (Fin r → ℤ) →+ (Fin f → ℤ)) (g : Fin f → (Fin r → ℤ))
    (hsplit : ∀ x, x = σ (pb x) + ∑ i, γ x i • g i) (u : Fin f → Aˣ) (hu : ∀ i, ((u i : A) : K) = unitMonomial e (g i))
    (q : Fin r → ℤ) :
    unitMonomial e q = unitMonomial (ToricChartCriterion.recentredUnits e σ) (pb q) * (((∏ i, u i ^ γ q i : Aˣ) : A) : K) := by
  rw [ToricChartCriterion.unitMonomial_recentredUnits, ToricChartCriterion.coe_prod_zpow_eq_unitMonomial_sum A e g u hu, ← unitMonomial_add, ← hsplit q]

theorem map_prod_units_zpow {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂) {f : ℕ} (u : Fin f → R₁ˣ)
    (n : Fin f → ℤ) :
    φ ((∏ i, u i ^ n i : R₁ˣ) : R₁) = ((∏ i, (Units.map (φ : R₁ →* R₂) (u i)) ^ n i : R₂ˣ) : R₂) := by
  rw [show φ ((∏ i, u i ^ n i : R₁ˣ) : R₁) = ((Units.map (φ : R₁ →* R₂) (∏ i, u i ^ n i) : R₂ˣ) : R₂) from rfl,
    map_prod]
  simp only [map_zpow]

theorem eq_top_of_span_kaehlerD_int_eq_top {R C : Type*} [CommRing R] [CommRing C] [Algebra R C] (G : Set C)
    (hG : Submodule.span C (KaehlerDifferential.D ℤ C '' G) = ⊤) (M : Submodule C Ω[C⁄R])
    (hM : ∀ z ∈ G, KaehlerDifferential.D R C z ∈ M) : M = ⊤ := by
  rw [eq_top_iff]
  rintro ω -
  obtain ⟨ω0, rfl⟩ := KaehlerDifferential.map_surjective ℤ R C ω
  have hmem := (Submodule.eq_top_iff'.mp hG) ω0
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    rw [KaehlerDifferential.map_D]
    exact hM z hz
  | zero => rw [map_zero]; exact zero_mem _
  | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
  | smul a x _ hx => rw [LinearMap.map_smul]; exact Submodule.smul_mem _ a hx

theorem span_kaehlerD_quotient_eq_top_of_monomial_generators {R B : Type*} [CommRing R] [CommRing B] (θ : R →+* B) (J : Ideal B) {n f : ℕ} (ws : Fin n → B)
    (G : Set (B ⧸ J)) (hG : Submodule.span (B ⧸ J) (KaehlerDifferential.D ℤ (B ⧸ J) '' G) = ⊤) (v : Fin f → Bˣ)
    (hv : ∀ i, ∃ j, ws j = v i)
    (hGen : ∀ z ∈ G, (∃ (r : R) (k : Fin f → ℤ), z = Ideal.Quotient.mk J (θ r) *
      Ideal.Quotient.mk J ((∏ i, v i ^ k i : Bˣ) : B)) ∨ ∃ j, z = Ideal.Quotient.mk J (ws j)) :
    letI := θ.toAlgebra
    Submodule.span (B ⧸ J) (Set.range fun j => KaehlerDifferential.D R (B ⧸ J) (Ideal.Quotient.mk J (ws j))) = ⊤ := by
  letI := θ.toAlgebra
  refine eq_top_of_span_kaehlerD_int_eq_top G hG _ fun z hz => ?_
  rcases hGen z hz with ⟨r, k, rfl⟩ | ⟨j, rfl⟩
  · rw [show Ideal.Quotient.mk J (θ r) = algebraMap R (B ⧸ J) r from rfl, Derivation.leibniz,
      Derivation.map_algebraMap, smul_zero, add_zero, map_prod_units_zpow]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ (kaehlerD_prod_zpow_mem_span Finset.univ _ k))
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hv i
    exact ⟨j, by simp only [hj]; rfl⟩
  · exact Submodule.subset_span ⟨j, rfl⟩

end RecentredToricChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
