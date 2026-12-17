import Foliation.Curves.GlobalStep.BlowupGaloisDescentComponents

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

universe u

section Gal
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L]

theorem algEquiv_apply_mem_integralClosureInField' (A : Subalgebra k K) (σ : L ≃ₐ[K] L) {x : L} (hx : x ∈ integralClosureInField (L := L) A) :
    σ x ∈ integralClosureInField (L := L) A := by
  obtain ⟨p, hp, hc, he⟩ := hx
  refine ⟨p, hp, hc, ?_⟩
  rw [← Polynomial.aeval_def] at he ⊢
  have := Polynomial.aeval_algHom_apply σ.toAlgHom x p
  rw [show σ x = σ.toAlgHom x from rfl, this, he, map_zero]

theorem mem_of_algebraMap_mem_integralClosureInField (A : Subalgebra k K) (hA : ∀ x : K, IsIntegral A x → x ∈ A) {x : K}
    (hx : algebraMap K L x ∈ integralClosureInField (L := L) A) : x ∈ A := by
  obtain ⟨p, hp, hcoef, he⟩ := hx
  rw [Polynomial.eval₂_at_apply, map_eq_zero_iff _ (algebraMap K L).injective] at he
  have hl : p ∈ Polynomial.lifts (algebraMap A K) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, hcoef j⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
  exact hA x ⟨q, hqm, by rw [← Polynomial.eval_map, hq]; exact he⟩

end Gal

theorem contractionOfPointIsCentre : ContractionOfPointIsCentre := by
  intro k K _ _ _ _ A hA L _ _ _ _ _ _ At hAt w hR S hAS vt hv1 hvS hvmul hvnon hvA hfq
  classical
  obtain ⟨R₀, hR₀, hwR₀⟩ := hR
  have hmemAt : ∀ x : L, x ∈ At ↔ x ∈ integralClosureInField (L := L) A := fun x => by rw [← SetLike.mem_coe, hAt]
  have hnorm : ∀ x : K, IsIntegral A x → x ∈ A := hA.2.2
  have hσAt : ∀ (σ : L ≃ₐ[K] L) (x : L), x ∈ At → σ x ∈ At := fun σ x hx =>
    (hmemAt _).2 (algEquiv_apply_mem_integralClosureInField' A σ ((hmemAt x).1 hx))

  have hv0 : vt 0 = 0 := by
    have h1 : vt 0 < 1 := hvnon 0 ⟨S.zero_mem, fun h => h.2.1 rfl⟩
    have h2 : vt 0 = vt 0 * vt 0 := by simpa using (hvmul 0 S.zero_mem 0 S.zero_mem).1
    have h3 : 0 ≤ vt 0 := (hvS 0 S.zero_mem).1
    nlinarith
  have hvprod : ∀ (s : Finset (L ≃ₐ[K] L)) (g : (L ≃ₐ[K] L) → L), (∀ i, g i ∈ S) →
      vt (∏ i ∈ s, g i) = ∏ i ∈ s, vt (g i) ∧ (∏ i ∈ s, g i) ∈ S := by
    intro s g hg
    refine Finset.induction_on s ⟨by simp [hv1], by simp⟩ ?_
    intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨by rw [(hvmul _ (hg a) _ ih.2).1, ih.1], S.mul_mem (hg a) ih.2⟩
  have hAw : A ≤ w.R := le_trans (Localizations.le_of_mem_spec hR₀) hwR₀.1
  have key : ∀ f : K, algebraMap K L f ∈ S → f ∈ w.R ∧ w.v f = vt (algebraMap K L f) := by
    intro f hf
    set z := algebraMap K L f with hz
    obtain ⟨x, hx, y, hy, hvy, hzxy⟩ := hfq z hf
    have hy0 : y ≠ 0 := by rintro rfl; exact hvy hv0

    let Q : (L ≃ₐ[K] L) → Ideal At := fun σ =>
      { carrier := {a | vt (σ (a : L)) = 0}
        add_mem' := fun {a b} ha hb => by
          show vt (σ ((a : L) + b)) = 0
          rw [map_add]
          have hle := (hvmul _ (hAS (hσAt σ _ a.2)) _ (hAS (hσAt σ _ b.2))).2
          have hge := (hvS _ (S.add_mem (hAS (hσAt σ _ a.2)) (hAS (hσAt σ _ b.2)))).1
          have ha' : vt (σ (a : L)) = 0 := ha
          have hb' : vt (σ (b : L)) = 0 := hb
          rw [ha', hb', max_self] at hle
          exact le_antisymm hle hge
        zero_mem' := by show vt (σ ((0 : At) : L)) = 0; simp [hv0]
        smul_mem' := fun c {a} ha => by
          show vt (σ ((c : L) * a)) = 0
          have ha' : vt (σ (a : L)) = 0 := ha
          rw [map_mul, (hvmul _ (hAS (hσAt σ _ c.2)) _ (hAS (hσAt σ _ a.2))).1, ha', mul_zero] }
    have hQprime : ∀ σ, (Q σ).IsPrime := by
      intro σ
      refine ⟨(Ideal.ne_top_iff_one _).2 ?_, fun {a b} hab => ?_⟩
      · show ¬ vt (σ ((1 : At) : L)) = 0
        simp [hv1]
      · have hab' : vt (σ ((a : L) * b)) = 0 := hab
        rw [map_mul, (hvmul _ (hAS (hσAt σ _ a.2)) _ (hAS (hσAt σ _ b.2))).1] at hab'
        exact mul_eq_zero.1 hab'

    let I : Ideal At :=
      { carrier := {a | (a : L) * z ∈ At}
        add_mem' := fun {a b} ha hb => by
          show ((a : L) + b) * z ∈ At
          rw [add_mul]; exact At.add_mem ha hb
        zero_mem' := by show ((0 : At) : L) * z ∈ At; simp
        smul_mem' := fun c {a} ha => by
          show ((c : L) * a) * z ∈ At
          rw [mul_assoc]; exact At.mul_mem c.2 ha }
    have hIstab : ∀ (τ : L ≃ₐ[K] L) (a : L), a * z ∈ At → τ a * z ∈ At := by
      intro τ a ha
      have : τ a * z = τ (a * z) := by rw [map_mul, hz, τ.commutes]
      rw [this]; exact hσAt τ _ ha
    have hyz : y * z = x := by rw [hzxy]; field_simp
    have hnot : ∀ σ, ¬ I ≤ Q σ := by
      intro σ hle
      have hy' : σ.symm y ∈ At := hσAt σ.symm y hy
      have hmem : (⟨σ.symm y, hy'⟩ : At) ∈ I := by
        show σ.symm y * z ∈ At
        exact hIstab σ.symm y (by rw [hyz]; exact hx)
      have := hle hmem
      have h' : vt (σ (σ.symm y)) = 0 := this
      rw [AlgEquiv.apply_symm_apply] at h'
      exact hvy h'
    have hav : ¬ ((I : Set At) ⊆ ⋃ σ ∈ ((Finset.univ : Finset (L ≃ₐ[K] L)) : Set (L ≃ₐ[K] L)),
        ((Q σ : Ideal At) : Set At)) := by
      rw [Ideal.subset_union_prime (1 : L ≃ₐ[K] L) 1 (fun σ _ _ _ => hQprime σ)]
      rintro ⟨σ, -, hle⟩
      exact hnot σ hle
    obtain ⟨d, hdI, hdQ⟩ := Set.not_subset.1 hav
    have hdI' : (d : L) * z ∈ At := hdI
    have hdQ' : ∀ σ : L ≃ₐ[K] L, vt (σ (d : L)) ≠ 0 := fun σ h =>
      hdQ (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ σ)) (show d ∈ ((Q σ : Ideal At) : Set At) from h))

    set nd : L := ∏ σ : L ≃ₐ[K] L, σ (d : L) with hnd
    have hndfix : ∀ τ : L ≃ₐ[K] L, τ nd = nd := by
      intro τ
      rw [hnd, map_prod]
      exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => rfl)
    obtain ⟨n₀, hn₀⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) nd).2 hndfix
    have hndS := hvprod Finset.univ (fun σ => σ (d : L)) (fun σ => hAS (hσAt σ _ d.2))
    have hndAt : nd ∈ At := Subalgebra.prod_mem At (fun σ _ => hσAt σ _ d.2)
    have hn₀A : n₀ ∈ A := mem_of_algebraMap_mem_integralClosureInField (L := L) A hnorm (by rw [hn₀]; exact (hmemAt _).1 hndAt)
    have hvnd : vt nd ≠ 0 := by
      rw [hndS.1]; exact Finset.prod_ne_zero_iff.2 (fun σ _ => hdQ' σ)
    have hznd : z * nd ∈ At := by
      rw [hnd, ← Finset.mul_prod_erase Finset.univ (fun σ : L ≃ₐ[K] L => σ (d : L)) (Finset.mem_univ 1),
        ← mul_assoc]
      refine At.mul_mem ?_ (Subalgebra.prod_mem At (fun σ _ => hσAt σ _ d.2))
      rw [AlgEquiv.one_apply, mul_comm]; exact hdI'
    have hfn₀A : f * n₀ ∈ A := mem_of_algebraMap_mem_integralClosureInField (L := L) A hnorm (by rw [map_mul, hn₀]; exact (hmemAt _).1 hznd)
    have e3 : w.v n₀ = vt nd := by rw [← hvA n₀ hn₀A, hn₀]
    have hwn : w.v n₀ ≠ 0 := by rw [e3]; exact hvnd
    have hn₀R : n₀ ∈ w.R := hAw hn₀A
    have hU : IsUnitIn w.R n₀ := by
      by_contra h; exact hwn ((w.supp n₀ hn₀R).2 h)
    have hn0 : n₀ ≠ 0 := hU.2.1
    have hfR : f ∈ w.R := by
      rw [← mul_inv_cancel_right₀ hn0 f]
      exact w.R.mul_mem (hAw hfn₀A) hU.2.2
    refine ⟨hfR, ?_⟩
    have e1 : w.v (f * n₀) = w.v f * w.v n₀ := w.mul f hfR n₀ hn₀R
    have e2 : w.v (f * n₀) = vt z * vt nd := by
      rw [← hvA _ hfn₀A, map_mul, hn₀]; exact (hvmul z hf nd hndS.2).1
    rw [e3] at e1
    exact mul_right_cancel₀ hvnd (e1.symm.trans e2)
  have hmemc : ∀ f : K, f ∈ contraction (K := K) S ↔ algebraMap K L f ∈ S := fun f => Iff.rfl
  refine ⟨fun f hf => (key f ((hmemc f).1 hf)).1, fun f hf => ?_⟩
  have hfS := (hmemc f).1 hf
  obtain ⟨-, hwf⟩ := key f hfS
  rw [hwf]
  refine ⟨(hvS _ hfS).2, ?_⟩
  have hU : IsUnitIn (contraction (K := K) S) f ↔ IsUnitIn S (algebraMap K L f) := by
    unfold IsUnitIn
    rw [hmemc, hmemc, map_inv₀, ne_eq, ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]
  rw [hU]
  constructor
  · intro hlt hUz
    have hm := (hvmul _ hUz.1 _ hUz.2.2).1
    rw [mul_inv_cancel₀ hUz.2.1, hv1] at hm
    have h1 := hvS _ hUz.1
    have h2 := hvS _ hUz.2.2
    nlinarith
  · intro hn; exact hvnon _ ⟨hfS, hn⟩

end Foliation.Curves.GlobalStep
