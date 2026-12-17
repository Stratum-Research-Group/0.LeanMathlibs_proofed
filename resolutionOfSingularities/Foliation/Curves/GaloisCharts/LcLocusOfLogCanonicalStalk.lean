import Foliation.Curves.GaloisCharts.ChartsAndBridges
import Foliation.Compat.Regularity.StalkRegularIntegrallyClosed

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels IsLocalRing

universe u

namespace Foliation.Curves.GaloisCharts

variable {K : Type*} [Field K]

theorem isNonunitIn_range_iff_not_isUnit_of_injective {A : Type*} [CommRing A] (g : A →+* K) (hg : Function.Injective g) (t : A) :
    IsNonunitIn (Set.range g) (g t) ↔ ¬ IsUnit t := by
  constructor
  · rintro (h | h) ⟨u, rfl⟩
    · have : g (u * u⁻¹ : Aˣ) = 1 := by simp
      rw [Units.val_mul, map_mul, h, zero_mul] at this
      exact zero_ne_one this
    · apply h
      refine ⟨(u⁻¹ : Aˣ), ?_⟩
      exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  · intro h
    by_cases h0 : g t = 0
    · exact Or.inl h0
    · right
      rintro ⟨s, hs⟩
      apply h
      have : g (t * s) = g 1 := by rw [map_mul, hs, map_one, mul_inv_cancel₀ h0]
      exact isUnit_iff_exists_inv.2 ⟨s, hg this⟩

variable {k S : Type*} [Field k] [Algebra k K] [CommRing S] [IsLocalRing S] [Algebra k S] [Algebra S K]

theorem inLogCanonicalLocus_of_generatesSaturation_logCanonicalAt (hι : Function.Injective (algebraMap S K))
    (hk : ∀ c : k, algebraMap S K (algebraMap k S c) = algebraMap k K c)
    (hfrac : ∀ z : K, ∃ a b : S, algebraMap S K b ≠ 0 ∧ z = algebraMap S K a / algebraMap S K b)
    (D : Derivation k K K) (hD : D ≠ 0) (R : Subalgebra k K)
    (hR : (R : Set K) = Set.range (algebraMap S K)) (θ : Derivation k S S) (hG : GeneratesSaturation D θ)
    (hlc : LogCanonicalAt θ (maximalIdeal S)) : InLogCanonicalLocus k D R := by
  set ι := algebraMap S K with hιdef
  have memR : ∀ z : K, z ∈ R ↔ ∃ t, ι t = z := by
    intro z; rw [← SetLike.mem_coe, hR]; rfl
  obtain ⟨l, hl⟩ : ∃ l : K, ∀ a : S, ι (θ a) = l * D (ι a) := (hG θ).2 ⟨1, (one_smul _ _).symm⟩

  have hDt : ∃ t : S, D (ι t) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hD
    ext z
    obtain ⟨a, b, hb, rfl⟩ := hfrac z
    have h1 : ι a = (ι a / ι b) * ι b := by field_simp
    have h2 := congrArg D h1
    rw [Derivation.leibniz, hcon a, hcon b, smul_zero, zero_add, smul_eq_mul] at h2
    rw [Derivation.zero_apply]
    exact (mul_eq_zero.1 h2.symm).resolve_left hb
  obtain ⟨t₀, ht₀⟩ := hDt
  have hsm : ∀ (c : k) (a : S), ι (c • a) = algebraMap k K c * ι a := fun c a => by
    rw [Algebra.smul_def, map_mul, hk]
  have hDs : ∀ (c : k) (z : K), D (algebraMap k K c * z) = algebraMap k K c * D z := fun c z => by
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]
  have gen : IsLocalGeneratorAt k D R l := by
    refine ⟨fun a ha => ?_, fun l' hl' => ?_⟩
    · obtain ⟨t, rfl⟩ := (memR a).1 ha
      rw [← hl]; exact (memR _).2 ⟨_, rfl⟩
    · have hm : ∀ t : S, ∃ s : S, ι s = l' * D (ι t) := fun t =>
        (memR _).1 (hl' _ ((memR _).2 ⟨t, rfl⟩))
      choose η₀ hη₀ using hm
      let η : Derivation k S S :=
        { toFun := η₀
          map_add' := fun a b => hι (by simp only [map_add, hη₀, mul_add])
          map_smul' := fun c a => hι (by
            rw [RingHom.id_apply, hη₀, hsm, hsm, hη₀, hDs]; ring)
          map_one_eq_zero' := by
            change η₀ 1 = 0
            exact hι (by rw [hη₀, map_one, D.map_one_eq_zero, mul_zero, map_zero])
          leibniz' := fun a b => by
            change η₀ (a * b) = a • η₀ b + b • η₀ a
            exact hι (by
              rw [hη₀, smul_eq_mul, smul_eq_mul, map_add, map_mul ι a b, map_mul ι a (η₀ b),
                map_mul ι b (η₀ a), hη₀, hη₀, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring) }
      obtain ⟨b, hb⟩ := (hG η).1 ⟨l', fun a => hη₀ a⟩
      refine ⟨ι b, (memR _).2 ⟨b, rfl⟩, ?_⟩
      have e1 : η₀ t₀ = b * θ t₀ := by
        have := congrArg (fun d : Derivation k S S => d t₀) hb
        simpa [η] using this
      have e2 := hη₀ t₀
      rw [e1, map_mul, hl] at e2
      apply mul_right_cancel₀ ht₀
      rw [← e2]; ring

  let e : S →+* R := ι.codRestrict R (fun t => (memR _).2 ⟨t, rfl⟩)
  have he : Function.Bijective e := by
    refine ⟨fun a b h => hι (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨t, ht⟩ := (memR x).1 x.2
    exact ⟨t, Subtype.ext ht⟩
  have nonU : ∀ t : S, IsNonunitIn (R : Set K) (ι t) ↔ t ∈ maximalIdeal S := by
    intro t
    rw [hR, isNonunitIn_range_iff_not_isUnit_of_injective ι hι, mem_maximalIdeal, mem_nonunits_iff]
  have hmax : maximalIdealOf k R = Ideal.map e (maximalIdeal S) := by
    unfold maximalIdealOf Ideal.map
    congr 1
    ext x
    obtain ⟨t, rfl⟩ := he.2 x
    constructor
    · intro h
      exact ⟨t, (nonU t).1 h, rfl⟩
    · rintro ⟨s, hs, hse⟩
      have := he.1 hse
      subst this
      exact (nonU s).2 hs
  have hsq : ∀ y : S, ι y ∈ ((↑) : R → K) '' ((maximalIdealOf k R ^ 2 : Ideal R) : Set R) ↔
      y ∈ maximalIdeal S ^ 2 := by
    intro y
    rw [hmax, ← Ideal.map_pow]
    constructor
    · rintro ⟨w, hw, hwy⟩
      have : w = e y := Subtype.ext hwy
      subst this
      rw [SetLike.mem_coe, ← Ideal.mem_comap, Ideal.comap_map_of_bijective e he] at hw
      exact hw
    · intro hy
      exact ⟨e y, Ideal.mem_map_of_mem e hy, rfl⟩
  have hit : ∀ (n : ℕ) (y : S), (fun a => l * D a)^[n] (ι y) = ι ((⇑θ)^[n] y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hl]
  refine ⟨l, gen, ?_⟩
  rcases hlc with ⟨b, hb⟩ | h
  · left
    refine ⟨ι b, (memR _).2 ⟨b, rfl⟩, ?_⟩
    show ¬ IsNonunitIn _ (l * D (ι b))
    rw [← hl, nonU]; exact hb
  · right
    intro n
    obtain ⟨y, hy, hn⟩ := h n
    refine ⟨ι y, (memR _).2 ⟨y, rfl⟩, (nonU y).2 hy, ?_⟩
    rw [hit, hsq]; exact hn

end Foliation.Curves.GaloisCharts

namespace Foliation.Curves.GaloisCharts

theorem inLogCanonicalLocus_stalk_of_foliationLogCanonicalAt : LogCanonicalAtImpliesInLcLocus.{u} := by
  intro k _ _ X f _ D hD x R hR hlc
  letI := functionFieldAlgebra f
  letI := stalkAlgebra f x
  obtain ⟨θ, hG, hθ⟩ := hlc
  refine inLogCanonicalLocus_of_generatesSaturation_logCanonicalAt (S := X.presheaf.stalk x) (IsFractionRing.injective _ _) ?_ ?_ D hD R hR θ hG hθ
  · intro c
    exact Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToFunctionField_germ x ⊤ trivial _
  · intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk x) z
    exact ⟨a, b, (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb), rfl⟩

end Foliation.Curves.GaloisCharts
