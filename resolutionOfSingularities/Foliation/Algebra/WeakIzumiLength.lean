import Mathlib

namespace Foliation.Algebra

open IsLocalRing Module

variable {R : Type*} [CommRing R]

lemma length_quotient_le_of_le {I J : Ideal R} (h : J ≤ I) :
    Module.length R (R ⧸ I) ≤ Module.length R (R ⧸ J) :=
  Module.length_le_of_surjective (Submodule.factor h) (Submodule.factor_surjective h)

lemma length_quotient_eq_add_of_le {I J : Ideal R} (h : J ≤ I) :
    Module.length R (R ⧸ J) = Module.length R (Submodule.map J.mkQ I) + Module.length R (R ⧸ I) := by
  refine Module.length_eq_add_of_exact (Submodule.map J.mkQ I).subtype (Submodule.factor h)
    (Submodule.injective_subtype _) (Submodule.factor_surjective h) ?_
  rw [LinearMap.exact_iff, Submodule.range_subtype]
  ext x
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective J x
  rw [LinearMap.mem_ker]
  show (Submodule.Quotient.mk x : R ⧸ I) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have h1 : y - x ∈ J := (Submodule.Quotient.eq J).1 hyx
    have h2 := I.sub_mem hy (h h1)
    simpa using h2

lemma length_quotient_maximalIdeal [IsLocalRing R] : Module.length R (R ⧸ maximalIdeal R) = 1 := by
  rw [Module.length_eq_one_iff, isSimpleModule_iff_quot_maximal]
  exact ⟨maximalIdeal R, maximalIdeal.isMaximal R, ⟨LinearEquiv.refl _ _⟩⟩

lemma length_pi_residueField [IsLocalRing R] (ι : Type*) [Fintype ι] :
    Module.length R (ι → R ⧸ maximalIdeal R) = Fintype.card ι := by
  rw [Module.length_pi_of_fintype]
  simp [length_quotient_maximalIdeal]

lemma card_le_length_map_mkQ_of_independent [IsLocalRing R] {ι : Type*} [Fintype ι] {I J : Ideal R} (e : ι → R)
    (he : ∀ i, e i ∈ I)
    (hind : ∀ c : ι → R, (∑ i, c i * e i) ∈ J → ∀ i, c i ∈ maximalIdeal R) :
    (Fintype.card ι : ℕ∞) ≤ Module.length R (Submodule.map J.mkQ I) := by
  classical
  let ψ : (ι → R) →ₗ[R] R ⧸ J :=
    J.mkQ ∘ₗ (∑ i, (LinearMap.toSpanSingleton R R (e i)) ∘ₗ LinearMap.proj i)
  have hψ : ∀ c, ψ c = J.mkQ (∑ i, c i * e i) := by
    intro c
    simp [ψ, smul_eq_mul]
  let π : (ι → R) →ₗ[R] (ι → R ⧸ maximalIdeal R) :=
    LinearMap.pi (fun i => (maximalIdeal R).mkQ ∘ₗ LinearMap.proj i)
  have hπ : ∀ c i, π c i = (maximalIdeal R).mkQ (c i) := fun c i => rfl
  have hker : LinearMap.ker ψ ≤ LinearMap.ker π := by
    intro c hc
    rw [LinearMap.mem_ker, hψ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
    rw [LinearMap.mem_ker]
    funext i
    rw [hπ, Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact hind c hc i
  have hπs : Function.Surjective π := by
    intro f
    refine ⟨fun i => (Submodule.mkQ_surjective _ (f i)).choose, ?_⟩
    funext i
    rw [hπ]
    exact (Submodule.mkQ_surjective _ (f i)).choose_spec
  have hrange : LinearMap.range ψ ≤ Submodule.map J.mkQ I := by
    rintro _ ⟨c, rfl⟩
    rw [hψ]
    exact Submodule.mem_map_of_mem (Ideal.sum_mem _ (fun i _ => I.mul_mem_left _ (he i)))
  have hls : Function.Surjective ((LinearMap.ker ψ).liftQ π hker) := by
    intro f
    obtain ⟨c, rfl⟩ := hπs f
    exact ⟨Submodule.Quotient.mk c, rfl⟩
  calc (Fintype.card ι : ℕ∞) = Module.length R (ι → R ⧸ maximalIdeal R) :=
        (length_pi_residueField ι).symm
    _ ≤ Module.length R ((ι → R) ⧸ LinearMap.ker ψ) :=
        Module.length_le_of_surjective _ hls
    _ = Module.length R (LinearMap.range ψ) := (LinearMap.quotKerEquivRange ψ).length_eq
    _ ≤ Module.length R (Submodule.map J.mkQ I) :=
        Module.length_le_of_injective (Submodule.inclusion hrange)
          (Submodule.inclusion_injective hrange)

lemma length_add_card_le_of_independent [IsLocalRing R] {ι : Type*} [Fintype ι] {I J : Ideal R} (hJI : J ≤ I)
    (e : ι → R) (he : ∀ i, e i ∈ I)
    (hind : ∀ c : ι → R, (∑ i, c i * e i) ∈ J → ∀ i, c i ∈ maximalIdeal R) :
    Module.length R (R ⧸ I) + Fintype.card ι ≤ Module.length R (R ⧸ J) := by
  rw [length_quotient_eq_add_of_le hJI, add_comm]
  exact add_le_add_left (card_le_length_map_mkQ_of_independent e he hind) _

lemma length_map_mkQ_le_of_le_range {M : Type*} [AddCommGroup M] [Module R M] {I J : Ideal R}
    (φ : M →ₗ[R] R ⧸ J) (h : Submodule.map J.mkQ I ≤ LinearMap.range φ) :
    Module.length R (Submodule.map J.mkQ I) ≤ Module.length R M :=
  (Module.length_le_of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)).trans
    (Module.length_le_of_surjective φ.rangeRestrict φ.surjective_rangeRestrict)

lemma length_quotient_pow_sup_le (x : R) (B : Ideal R) (N : ℕ) :
    Module.length R (R ⧸ (Ideal.span {x ^ N} ⊔ B)) ≤
      N * Module.length R (R ⧸ (Ideal.span {x} ⊔ B)) := by
  induction N with
  | zero =>
    have : Ideal.span {x ^ 0} ⊔ B = ⊤ := by simp
    rw [this]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.2 rfl
    simp [Module.length_eq_zero]
  | succ N ih =>
    have hle : Ideal.span {x ^ (N + 1)} ⊔ B ≤ Ideal.span {x ^ N} ⊔ B :=
      sup_le_sup_right (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow x (Nat.le_succ N))) _
    rw [length_quotient_eq_add_of_le hle]
    set J := Ideal.span {x ^ (N + 1)} ⊔ B with hJ
    have hker : Ideal.span {x} ⊔ B ≤
        LinearMap.ker (J.mkQ ∘ₗ LinearMap.toSpanSingleton R R (x ^ N)) := by
      refine sup_le ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.comp_apply,
          LinearMap.toSpanSingleton_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          smul_eq_mul, ← pow_succ']
        exact Ideal.mem_sup_left (Ideal.subset_span rfl)
      · intro b hb
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
        exact Ideal.mem_sup_right (B.mul_mem_right _ hb)
    let φ := (Ideal.span {x} ⊔ B).liftQ (J.mkQ ∘ₗ LinearMap.toSpanSingleton R R (x ^ N)) hker
    have hr : Submodule.map J.mkQ (Ideal.span {x ^ N} ⊔ B) ≤ LinearMap.range φ := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      refine ⟨Submodule.Quotient.mk s, ?_⟩
      simp only [φ, Submodule.liftQ_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
        Submodule.mkQ_apply, smul_eq_mul]
      rw [eq_comm, Submodule.Quotient.eq]
      have hbJ : b ∈ J := Ideal.mem_sup_right hb
      convert hbJ using 1
      ring
    calc _ ≤ Module.length R (R ⧸ (Ideal.span {x} ⊔ B)) +
          N * Module.length R (R ⧸ (Ideal.span {x} ⊔ B)) :=
          add_le_add (length_map_mkQ_le_of_le_range φ hr) ih
      _ = ((N + 1 : ℕ) : ℕ∞) * Module.length R (R ⧸ (Ideal.span {x} ⊔ B)) := by
          push_cast; ring

lemma length_quotient_pow_family_sup_le : ∀ (p : ℕ) (z : Fin p → R) (n : Fin p → ℕ) (B : Ideal R),
    Module.length R (R ⧸ (B ⊔ Ideal.span (Set.range fun i => z i ^ n i))) ≤
      (∏ i, (n i : ℕ∞)) * Module.length R (R ⧸ (B ⊔ Ideal.span (Set.range z)))
  | 0, z, n, B => by
    have h1 : Set.range (fun i : Fin 0 => z i ^ n i) = ∅ := Set.range_eq_empty _
    have h2 : Set.range z = ∅ := Set.range_eq_empty _
    have h3 : B ⊔ Ideal.span (Set.range fun i : Fin 0 => z i ^ n i) =
        B ⊔ Ideal.span (Set.range z) := by rw [h1, h2]
    rw [h3]
    simp
  | p + 1, z, n, B => by
    have e1 : Set.range (fun i => z i ^ n i) =
        insert (z 0 ^ n 0) (Set.range fun i : Fin p => z i.succ ^ n i.succ) := by
      ext y; simp [Fin.exists_fin_succ, eq_comm]
    have e2 : Set.range z = insert (z 0) (Set.range fun i : Fin p => z i.succ) := by
      ext y; simp [Fin.exists_fin_succ, eq_comm]
    rw [e1, e2, Ideal.span_insert, Ideal.span_insert, Fin.prod_univ_succ]
    have ih := length_quotient_pow_family_sup_le p (fun i => z i.succ) (fun i => n i.succ)
      (B ⊔ Ideal.span {z 0 ^ n 0})
    have hx := length_quotient_pow_sup_le (z 0) (B ⊔ Ideal.span (Set.range fun i : Fin p => z i.succ)) (n 0)
    have a1 : B ⊔ (Ideal.span {z 0 ^ n 0} ⊔ Ideal.span (Set.range fun i : Fin p => z i.succ ^ n i.succ))
        = B ⊔ Ideal.span {z 0 ^ n 0} ⊔ Ideal.span (Set.range fun i : Fin p => z i.succ ^ n i.succ) := by
      rw [sup_assoc]
    have a2 : B ⊔ Ideal.span {z 0 ^ n 0} ⊔ Ideal.span (Set.range fun i : Fin p => z i.succ) =
        Ideal.span {z 0 ^ n 0} ⊔ (B ⊔ Ideal.span (Set.range fun i : Fin p => z i.succ)) := by
      rw [sup_comm B, sup_assoc]
    have a3 : B ⊔ (Ideal.span {z 0} ⊔ Ideal.span (Set.range fun i : Fin p => z i.succ)) =
        Ideal.span {z 0} ⊔ (B ⊔ Ideal.span (Set.range fun i : Fin p => z i.succ)) := by
      rw [← sup_assoc, sup_comm B, sup_assoc]
    rw [a1, a3]
    rw [a2] at ih
    calc _ ≤ _ := ih
      _ ≤ (∏ i : Fin p, (n i.succ : ℕ∞)) * ((n 0 : ℕ∞) *
            Module.length R (R ⧸ (Ideal.span {z 0} ⊔
              (B ⊔ Ideal.span (Set.range fun i : Fin p => z i.succ))))) := by gcongr
      _ = _ := by ring

end Foliation.Algebra
