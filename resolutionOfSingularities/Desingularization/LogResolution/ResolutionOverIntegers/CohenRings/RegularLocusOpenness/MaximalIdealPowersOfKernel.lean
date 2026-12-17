import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularSequenceOfRegularLocal
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RegularSystemComplement
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothFlat
open IsLocalRing MvPolynomial Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
universe u v w

theorem mem_maximalIdeal_pow_mul_ker_of_mem_pow_succ {R R' : Type w} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [CommRing R'] [IsRegularLocalRing R']
    (θ : R →+* R') (hθ : Function.Surjective θ) (s : ℕ) {f : R} (hf : f ∈ maximalIdeal R ^ (s + 1)) (h0 : θ f = 0) :
    f ∈ maximalIdeal R ^ s * RingHom.ker θ := by
  have := IsLocalHom.of_surjective θ hθ
  obtain ⟨d, u, hum, hu, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.exists_complement_of_isPartOfRegularSystemOfParameters (R := R') (s := 0) Fin.elim0
    ⟨fun l => l.elim0, linearIndependent_empty_type⟩
  rw [Set.range_eq_empty, Set.empty_union] at hu
  rw [Nat.zero_add] at hd
  choose y hy using fun i => hθ (u i)
  set 𝔫 := maximalIdeal R
  set 𝔞 := RingHom.ker θ
  set Y := Ideal.span (Set.range y)
  have hmem : ∀ x, x ∈ 𝔫 ↔ θ x ∈ maximalIdeal R' := fun x => by
    simp only [𝔫, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  have hY : Y ≤ 𝔫 := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (hmem _).2 (hy i ▸ hum i))
  have h𝔞 : 𝔞 ≤ 𝔫 := fun x hx => (hmem x).2 (by rw [show θ x = 0 from hx]; exact zero_mem _)
  have hn : 𝔫 = 𝔞 ⊔ Y := by
    refine le_antisymm (fun x hx => ?_) (sup_le h𝔞 hY)
    have h1 : θ x ∈ Y.map θ := by
      rw [Ideal.map_span, ← Set.range_comp, show θ ∘ y = u from funext hy, hu]; exact (hmem x).1 hx
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hθ, sup_comm] at h1
    exact h1
  have hstep : ∀ t, s ≤ t → 𝔫 * Y ^ t ≤ 𝔫 ^ s * 𝔞 ⊔ Y ^ (t + 1) := fun t ht => by
    rw [hn, Ideal.sup_mul, ← hn, ← pow_succ', mul_comm 𝔞]
    exact sup_le_sup_right (Ideal.mul_mono_left ((Ideal.pow_right_mono hY t).trans (Ideal.pow_le_pow_right ht))) _
  have h1 : ∀ t, 𝔫 ^ (t + 1) ≤ 𝔫 ^ t * 𝔞 ⊔ Y ^ (t + 1) := fun t => by
    induction t with
    | zero => simp only [zero_add, pow_one, pow_zero, one_mul]; exact hn.le
    | succ t ih =>
      rw [pow_succ' 𝔫 (t + 1)]
      refine (Ideal.mul_mono_right ih).trans ?_
      rw [Ideal.mul_sup, ← mul_assoc, ← pow_succ']
      refine sup_le le_sup_left ?_
      rw [hn, Ideal.sup_mul, ← hn, ← pow_succ', mul_comm 𝔞]
      exact sup_le_sup_right (Ideal.mul_mono_left (Ideal.pow_right_mono hY _)) _
  have h2 : ∀ t, f ∈ 𝔫 ^ s * 𝔞 ⊔ Y ^ (s + 1 + t) := fun t => by
    induction t with
    | zero => exact h1 s hf
    | succ t ih =>
      obtain ⟨g, hg, x, hx, rfl⟩ := Submodule.mem_sup.1 ih
      obtain ⟨G, hG, rfl⟩ := exists_isHomogeneous_eval_eq_of_mem_span_pow y _ x hx
      have e0 : eval u (map θ G) = 0 := by
        have hg0 : θ g = 0 := Ideal.mul_le_right hg
        rw [map_add, hg0, zero_add] at h0
        rw [← h0, eval_map, ← show θ ∘ y = u from funext hy, ← eval₂_id, eval₂_comp_left, RingHom.comp_id]
      have hc := regularLocalFormCoeffMemMaximalIdeal R' u hu hd _ (map θ G) (hG.map θ) (by rw [e0]; exact zero_mem _)
      have := eval_mem_mul_span_pow_of_isHomogeneous y 𝔫 _ G hG fun α => (hmem _).2 (by simpa only [coeff_map] using hc α)
      exact add_mem (Ideal.mem_sup_left hg) (hstep (s + 1 + t) (by omega) this)
  have h3 := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ (𝔫 ^ s * 𝔞)) 𝔫 (maximalIdeal.isMaximal R).ne_top
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot R, ← h3, Submodule.mem_iInf]
  intro t
  obtain ⟨g, hg, x, hx, rfl⟩ := Submodule.mem_sup.1 (h2 t)
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hg, zero_add]
  have hx' : x ∈ 𝔫 ^ t := Ideal.pow_le_pow_right (by omega) (Ideal.pow_right_mono hY _ hx)
  have := Submodule.smul_mem_smul hx' (Submodule.mem_top (x := (1 : R ⧸ (𝔫 ^ s * 𝔞))))
  rwa [← Algebra.algebraMap_eq_smul_one] at this

theorem mem_pow_mul_map_maximalIdeal_of_mem_pow_succ {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {σ : Type v} [Finite σ]
    (N : Ideal (MvPolynomial σ A)) [N.IsPrime] (hN : (maximalIdeal A).map C ≤ N) (s : ℕ) {f : Localization.AtPrime N}
    (hf : f ∈ maximalIdeal _ ^ (s + 1)) (h0 : f ∈ (maximalIdeal A).map (algebraMap A (Localization.AtPrime N))) :
    f ∈ maximalIdeal _ ^ s * (maximalIdeal A).map (algebraMap A (Localization.AtPrime N)) := by
  let π := map (σ := σ) (residue A)
  have hπ : Function.Surjective π := map_surjective _ residue_surjective
  have hker : RingHom.ker π = (maximalIdeal A).map C := by rw [ker_map, ker_residue]
  have : (N.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ (hker ▸ hN)
  have hc : N = (N.map π).comap π := by
    rw [Ideal.comap_map_of_surjective _ hπ, ← RingHom.ker_eq_comap_bot, hker, sup_eq_left.2 hN]
  let θ := Localization.localRingHom N (N.map π) π hc
  have hθ : Function.Surjective θ := fun z => by
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (N.map π).primeCompl z
    obtain ⟨a, rfl⟩ := hπ a
    obtain ⟨b', hb⟩ := hπ b
    have hb' : b' ∈ N.primeCompl := fun h => b.2 (hb ▸ Ideal.mem_map_of_mem π h)
    exact ⟨IsLocalization.mk' _ a ⟨b', hb'⟩, by rw [Localization.localRingHom_mk']; congr 1; exact Subtype.ext hb⟩
  have hk : RingHom.ker θ = (maximalIdeal A).map (algebraMap A (Localization.AtPrime N)) := by
    rw [IsScalarTower.algebraMap_eq A (MvPolynomial σ A), ← Ideal.map_map, algebraMap_eq, ← hker]
    refine le_antisymm (fun z hz => ?_) (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
    · obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective N.primeCompl z
      rw [RingHom.mem_ker, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hz
      obtain ⟨m, hm⟩ := hz
      have hm0 : (m : MvPolynomial σ (ResidueField A)) ≠ 0 := fun h => m.2 (h ▸ zero_mem _)
      show IsLocalization.mk' _ a b ∈ _
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ((mul_eq_zero.1 hm).resolve_left hm0))
    · show θ (algebraMap _ _ a) = 0
      rw [Localization.localRingHom_to_map, show π a = 0 from ha, map_zero]
  rw [← hk] at h0 ⊢
  exact mem_maximalIdeal_pow_mul_ker_of_mem_pow_succ θ hθ s hf h0

theorem exists_finset_rename_mem_pow_comap {A : Type u} [CommRing A] {B : Type v} (N : Ideal (MvPolynomial B A)) (k : ℕ) {f : MvPolynomial B A}
    (hf : f ∈ N ^ k) : ∃ F : Finset B, ∀ F' : Finset B, F ⊆ F' →
      ∃ g ∈ N.comap (rename (Subtype.val : F' → B)) ^ k, rename Subtype.val g = f := by
  classical
  have h0 : ∀ f : MvPolynomial B A, ∀ F' : Finset B, f.vars ⊆ F' → ∃ g : MvPolynomial F' A, rename Subtype.val g = f :=
    fun f F' h => exists_rename_eq_of_vars_subset_range f _ Subtype.val_injective fun x hx => ⟨⟨x, h hx⟩, rfl⟩
  induction k generalizing f with
  | zero => exact ⟨f.vars, fun F' h => (h0 f F' h).imp fun g hg => ⟨by simp, hg⟩⟩
  | succ k ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun x hx m hm => ?_) fun x y ⟨F₁, h₁⟩ ⟨F₂, h₂⟩ => ?_
    · obtain ⟨F, hF⟩ := ih hx
      refine ⟨F ∪ m.vars, fun F' h => ?_⟩
      obtain ⟨g, hg, rfl⟩ := hF F' (Finset.subset_union_left.trans h)
      obtain ⟨g', rfl⟩ := h0 m F' (Finset.subset_union_right.trans h)
      exact ⟨g * g', by rw [pow_succ]; exact Ideal.mul_mem_mul hg hm, map_mul _ _ _⟩
    · refine ⟨F₁ ∪ F₂, fun F' h => ?_⟩
      obtain ⟨g, hg, rfl⟩ := h₁ F' (Finset.subset_union_left.trans h)
      obtain ⟨g', hg', rfl⟩ := h₂ F' (Finset.subset_union_right.trans h)
      exact ⟨g + g', add_mem hg hg', map_add _ _ _⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothFlat
