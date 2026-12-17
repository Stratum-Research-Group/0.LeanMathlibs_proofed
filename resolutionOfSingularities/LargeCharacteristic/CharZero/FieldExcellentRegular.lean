import Mathlib
import LargeCharacteristic.Foundations.RegularQuotient
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.FormalFibreTransfer
import LargeCharacteristic.CharZero.FieldExcellentJacobian

noncomputable section

namespace LargeCharacteristic.CharZero

open IsLocalRing

theorem fieldExcellentRegular_ker_eq_bot {C D : Type*} [CommRing C] [CommRing D] [IsRegularLocalRing C]
    [IsRegularLocalRing D] (π : C →+* D) (hπ : Function.Surjective π)
    (hker : RingHom.ker π ≤ maximalIdeal C ^ 2) : RingHom.ker π = ⊥ := by
  classical
  have hmD : (maximalIdeal C).map π = maximalIdeal D := map_maximalIdeal_of_surjective π hπ
  have hmC : (maximalIdeal D).comap π = maximalIdeal C := by
    have : ((maximalIdeal D).comap π).IsMaximal := Ideal.comap_isMaximal_of_surjective π hπ
    exact IsLocalRing.eq_maximalIdeal this
  obtain ⟨s, hscard, hsspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal D).fg_of_isNoetherianRing
  let l : D → C := Function.surjInv hπ
  have hl : ∀ x, π (l x) = x := Function.surjInv_eq hπ
  have hT : Ideal.span (l '' (s : Set D)) = maximalIdeal C := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨t, ht, rfl⟩
      rw [← hmC, SetLike.mem_coe, Ideal.mem_comap, hl, ← hsspan]
      exact Submodule.subset_span ht
    · have hmap : (Ideal.span (l '' (s : Set D))).map π = maximalIdeal D := by
        rw [Ideal.map_span, ← Set.image_comp]
        have : (π ∘ l) '' (s : Set D) = (s : Set D) := by
          ext x; simp [hl]
        rw [this]
        exact hsspan
      have h0 : (maximalIdeal D).comap π = Ideal.span (l '' (s : Set D)) ⊔ RingHom.ker π := by
        rw [← hmap, Ideal.comap_map_of_surjective π hπ, ← RingHom.ker_eq_comap_bot]
      have h1 : maximalIdeal C ≤ Ideal.span (l '' (s : Set D)) ⊔ maximalIdeal C • maximalIdeal C :=
        calc maximalIdeal C = (maximalIdeal D).comap π := hmC.symm
          _ = Ideal.span (l '' (s : Set D)) ⊔ RingHom.ker π := h0
          _ ≤ Ideal.span (l '' (s : Set D)) ⊔ maximalIdeal C • maximalIdeal C :=
            sup_le_sup_left (by rw [Ideal.smul_eq_mul, ← pow_two]; exact hker) _
      exact Submodule.le_of_le_smul_of_le_jacobson_bot (maximalIdeal C).fg_of_isNoetherianRing
        (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge h1
  have hle : (maximalIdeal C).spanFinrank ≤ (maximalIdeal D).spanFinrank := by
    rw [← hT, ← hscard]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (s.finite_toSet.image l)).trans ?_
    rw [← Finset.coe_image, Set.ncard_coe_finset]
    exact Finset.card_image_le
  by_contra hne
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have := IsRegularLocalRing.isDomain C
  have hnz : x ∈ nonZeroDivisors C := mem_nonZeroDivisors_of_ne_zero hx0
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnz
  have h2 : ringKrullDim D ≤ ringKrullDim (C ⧸ Ideal.span {x}) := by
    have hsp : Ideal.span {x} ≤ RingHom.ker π := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hx
    have hsurj : Function.Surjective (Ideal.Quotient.lift (Ideal.span {x}) π
        (fun a ha => (RingHom.mem_ker).mp (hsp ha))) :=
      Ideal.Quotient.lift_surjective_of_surjective _ _ hπ
    exact ringKrullDim_le_of_surjective _ hsurj
  have hC := (isRegularLocalRing_iff C).mp inferInstance
  have hD := (isRegularLocalRing_iff D).mp inferInstance
  have h3 : ringKrullDim D + 1 ≤ ringKrullDim D := by
    calc ringKrullDim D + 1 ≤ ringKrullDim (C ⧸ Ideal.span {x}) + 1 := by gcongr
      _ ≤ ringKrullDim C := h1
      _ = (maximalIdeal C).spanFinrank := hC.symm
      _ ≤ (maximalIdeal D).spanFinrank := by exact_mod_cast hle
      _ = ringKrullDim D := hD
  rw [← hD] at h3
  have h4 : (((maximalIdeal D).spanFinrank + 1 : ℕ) : WithBot ℕ∞) ≤ (maximalIdeal D).spanFinrank := by
    exact_mod_cast h3
  exact absurd (by exact_mod_cast h4 : (maximalIdeal D).spanFinrank + 1 ≤ (maximalIdeal D).spanFinrank)
    (by omega)

theorem fieldExcellentRegular_generators {A : Type*} [CommRing A] [IsRegularLocalRing A] (I : Ideal A)
    [IsRegularLocalRing (A ⧸ I)] :
    ∃ (h : ℕ) (g : Fin h → A), (∀ j, g j ∈ I) ∧
      (∀ a : Fin h → A, ∑ j, a j * g j ∈ maximalIdeal A ^ 2 → ∀ j, a j ∈ maximalIdeal A) ∧
      Ideal.span (Set.range g) = I := by
  classical
  have hIt : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  have hIm : I ≤ maximalIdeal A := IsLocalRing.le_maximalIdeal hIt
  let v : I → CotangentSpace A := fun x => (maximalIdeal A).toCotangent ⟨x.1, hIm x.2⟩
  obtain ⟨ι, a, ha, hsp, hli⟩ := exists_linearIndependent' (ResidueField A) v
  have : Finite ι := hli.finite
  have : Fintype ι := Fintype.ofFinite ι
  let σ := (Fintype.equivFin ι).symm
  let g : Fin (Fintype.card ι) → A := fun j => (a (σ j)).1
  have hg : ∀ j, g j ∈ I := fun j => (a (σ j)).2
  have hgm : ∀ j, g j ∈ maximalIdeal A := fun j => hIm (hg j)
  have hli' : LinearIndependent (ResidueField A) (fun j => v (a (σ j))) := hli.comp σ σ.injective
  have hind : ∀ c : Fin (Fintype.card ι) → A,
      ∑ j, c j * g j ∈ maximalIdeal A ^ 2 → ∀ j, c j ∈ maximalIdeal A := by
    intro c hc j
    have hmem : ∑ j, c j * g j ∈ maximalIdeal A :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hgm j)
    have h0 := (Ideal.toCotangent_eq_zero _ ⟨_, hmem⟩).mpr hc
    have hsum : (⟨_, hmem⟩ : maximalIdeal A) = ∑ j, c j • (⟨g j, hgm j⟩ : maximalIdeal A) := by
      ext1
      simp [smul_eq_mul]
    rw [hsum, map_sum] at h0
    have h1 : ∑ j, residue A (c j) • v (a (σ j)) = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
    have := Fintype.linearIndependent_iff.mp hli' _ h1 j
    rwa [residue_eq_zero_iff] at this
  have hspanle : Ideal.span (Set.range g) ≤ I := by
    rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hg j

  have hcomb : ∀ x ∈ I, ∃ c : Fin (Fintype.card ι) → A, x - ∑ j, c j * g j ∈ maximalIdeal A ^ 2 := by
    intro x hx
    have hvx : v ⟨x, hx⟩ ∈ Submodule.span (ResidueField A) (Set.range fun j => v (a (σ j))) := by
      have h2 : Set.range (fun j => v (a (σ j))) = Set.range (v ∘ a) := by
        ext z; constructor
        · rintro ⟨j, rfl⟩; exact ⟨σ j, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp⟩
      rw [h2, hsp]
      exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun (ResidueField A) |>.mp hvx
    choose b hb using fun j => residue_surjective (c j)
    refine ⟨b, ?_⟩
    have hmem : x - ∑ j, b j * g j ∈ maximalIdeal A :=
      Ideal.sub_mem _ (hIm hx) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hgm j))
    have hsum : (⟨_, hmem⟩ : maximalIdeal A) =
        ⟨x, hIm hx⟩ - ∑ j, b j • (⟨g j, hgm j⟩ : maximalIdeal A) := by
      ext1
      simp [smul_eq_mul]
    rw [← Ideal.toCotangent_eq_zero _ ⟨_, hmem⟩, hsum, map_sub, map_sum, sub_eq_zero]
    change v ⟨x, hx⟩ = _
    rw [← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hb j, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
  refine ⟨_, g, hg, hind, le_antisymm hspanle ?_⟩

  have hreg := (regularQuotient_of_independent g hgm hind).1
  let π : A ⧸ Ideal.span (Set.range g) →+* A ⧸ I := Ideal.Quotient.factor hspanle
  have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective hspanle
  have hker : RingHom.ker π ≤ maximalIdeal (A ⧸ Ideal.span (Set.range g)) ^ 2 := by
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hxI : x ∈ I := by
      rw [RingHom.mem_ker] at hy
      exact Ideal.Quotient.eq_zero_iff_mem.mp hy
    obtain ⟨c, hc⟩ := hcomb x hxI
    have hx : Ideal.Quotient.mk (Ideal.span (Set.range g)) x =
        Ideal.Quotient.mk (Ideal.span (Set.range g)) (x - ∑ j, c j * g j) := by
      rw [Ideal.Quotient.eq]
      have : x - (x - ∑ j, c j * g j) = ∑ j, c j * g j := by ring
      rw [this]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    rw [hx, ← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hc
  have hbot := fieldExcellentRegular_ker_eq_bot π hπ hker
  intro x hx
  have : Ideal.Quotient.mk (Ideal.span (Set.range g)) x ∈ RingHom.ker π := by
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
  exact this

variable {k : Type*} [Field k] [CharZero k]

theorem fieldExcellentRegular_away {m : ℕ} {B : Type*} [CommRing B]
    (f : MvPolynomial (Fin m) k →+* B) (hf : Function.Surjective f) (q : Ideal B) [q.IsPrime]
    (hq : IsRegularLocalRing (Localization.AtPrime q)) :
    ∃ b ∉ q, ∀ (q' : Ideal B) [q'.IsPrime], b ∉ q' →
      IsRegularLocalRing (Localization.AtPrime q') := by
  classical

  have hloc : ∀ (y : Ideal B) [y.IsPrime],
      IsRegularLocalRing (Localization.AtPrime (y.comap f) ⧸
        (RingHom.ker f).map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (y.comap f))))
        ↔ IsRegularLocalRing (Localization.AtPrime y) := by
    intro y _
    obtain ⟨e, -⟩ := formalFibreTransfer_equiv f hf y (RingHom.ker f) le_rfl
    have hIf : ((RingHom.ker f).map f).map (algebraMap B (Localization.AtPrime y)) = ⊥ := by
      rw [(Ideal.map_eq_bot_iff_le_ker f).mpr le_rfl, Ideal.map_bot]
    let e' := (e.trans (Ideal.quotEquivOfEq hIf)).trans (RingEquiv.quotientBot _)
    exact ⟨fun h => IsRegularLocalRing.of_ringEquiv e', fun h => IsRegularLocalRing.of_ringEquiv e'.symm⟩
  have hIQ : ∀ (y : Ideal B) [y.IsPrime], RingHom.ker f ≤ y.comap f := fun y _ z hz => by
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hz]; exact zero_mem _
  have hQreg := (hloc q).mpr hq

  obtain ⟨h, g', hg'I, hind', hspan'⟩ := fieldExcellentRegular_generators
    (A := Localization.AtPrime (q.comap f))
    ((RingHom.ker f).map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (q.comap f))))
  choose x hx using fun j => (IsLocalization.mem_map_algebraMap_iff (q.comap f).primeCompl
    (Localization.AtPrime (q.comap f))).mp (hg'I j)
  let g : Fin h → MvPolynomial (Fin m) k := fun j => ((x j).1 : MvPolynomial (Fin m) k)
  have hgI : ∀ j, g j ∈ RingHom.ker f := fun j => (x j).1.2
  have hgQ : ∀ j, g j ∈ q.comap f := fun j => hIQ q (hgI j)
  have hu : ∀ j, IsUnit (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (q.comap f))
      ((x j).2 : MvPolynomial (Fin m) k)) := fun j => IsLocalization.map_units _ (x j).2
  have hind : ∀ a : Fin h → Localization.AtPrime (q.comap f),
      ∑ j, a j * algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (q.comap f)) (g j) ∈
        maximalIdeal (Localization.AtPrime (q.comap f)) ^ 2 →
        ∀ j, a j ∈ maximalIdeal (Localization.AtPrime (q.comap f)) := by
    intro a ha j
    have hsum : ∑ j, a j * algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (q.comap f)) (g j) =
        ∑ j, (a j * algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (q.comap f))
          ((x j).2 : MvPolynomial (Fin m) k)) * g' j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, mul_comm (algebraMap _ _ _) (g' j), hx j]
    rw [hsum] at ha
    have h1 := hind' _ ha j
    rcases (maximalIdeal.isMaximal _).isPrime.mem_or_mem h1 with h2 | h2
    · exact h2
    · exact absurd (hu j) ((IsLocalRing.mem_maximalIdeal _).mp h2)

  obtain ⟨e, he⟩ := jacobianZero_exists_det (q.comap f) g hgQ hind

  have hspanQ : (RingHom.ker f).map (algebraMap (MvPolynomial (Fin m) k)
      (Localization.AtPrime (q.comap f))) =
      (Ideal.span (Set.range g)).map (algebraMap (MvPolynomial (Fin m) k)
        (Localization.AtPrime (q.comap f))) := by
    apply le_antisymm
    · rw [← hspan', Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have : g' j = algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (q.comap f)) (g j) *
          ↑(hu j).unit⁻¹ := by
        rw [← hx j, mul_assoc, (hu j).mul_val_inv, mul_one]
      rw [SetLike.mem_coe, this]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩))
    · refine Ideal.map_mono ?_
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hgI j
  have hone : ∀ l ∈ RingHom.ker f, ∃ s ∈ (q.comap f).primeCompl, s * l ∈ Ideal.span (Set.range g) := by
    intro l hl
    have h1 := Ideal.mem_map_of_mem (algebraMap (MvPolynomial (Fin m) k)
      (Localization.AtPrime (q.comap f))) hl
    rw [hspanQ, IsLocalization.mem_map_algebraMap_iff (q.comap f).primeCompl] at h1
    obtain ⟨⟨⟨y, hy⟩, s⟩, hys⟩ := h1
    dsimp only at hys
    rw [← map_mul, IsLocalization.eq_iff_exists (q.comap f).primeCompl] at hys
    obtain ⟨c, hc⟩ := hys
    refine ⟨c * s, mul_mem c.2 s.2, ?_⟩
    have : (c : MvPolynomial (Fin m) k) * s * l = c * y := by rw [← hc]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ hy
  obtain ⟨t, ht⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker f)
  choose! sl hsl hslm using hone
  let S : MvPolynomial (Fin m) k := ∏ l ∈ t, sl l
  have hS : S ∈ (q.comap f).primeCompl :=
    Submonoid.prod_mem _ fun l hl => hsl l (ht ▸ Ideal.subset_span hl)
  have hSI : ∀ z ∈ RingHom.ker f, S * z ∈ Ideal.span (Set.range g) := by
    intro z hz
    rw [← ht] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      have : S = sl w * ∏ l ∈ t.erase w, sl l := (Finset.mul_prod_erase t sl hw).symm
      rw [this, mul_comm (sl w), mul_assoc]
      exact Ideal.mul_mem_left _ _ (hslm w (ht ▸ Ideal.subset_span hw))
    | zero => rw [mul_zero]; exact zero_mem _
    | add u w _ _ hu hw => rw [mul_add]; exact add_mem hu hw
    | smul a u _ hu => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hu

  set Δ := (Matrix.of fun i j => MvPolynomial.pderiv (e i) (g j)).det with hΔ
  refine ⟨f (Δ * S), fun hb => ?_, fun q' _ hb => ?_⟩
  · rw [← Ideal.mem_comap] at hb
    rcases Ideal.IsPrime.mem_or_mem inferInstance hb with h1 | h1
    · exact he h1
    · exact hS h1
  rw [← Ideal.mem_comap] at hb
  have hΔ' : Δ ∉ q'.comap f := fun h1 => hb (Ideal.mul_mem_right _ _ h1)
  have hS' : S ∉ q'.comap f := fun h1 => hb (Ideal.mul_mem_left _ _ h1)
  have hgQ' : ∀ j, g j ∈ q'.comap f := fun j => hIQ q' (hgI j)
  let d : Fin h → MvPolynomial (Fin m) k →+ MvPolynomial (Fin m) k := fun i =>
    (MvPolynomial.pderiv (e i)).toLinearMap.toAddMonoidHom
  have hdl : ∀ i a b, d i (a * b) = a * d i b + b * d i a := fun i a b => by
    simp only [d, LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe, Derivation.leibniz,
      smul_eq_mul]
  have hind2 := regularQuotient_independent_of_derivation (q'.comap f) g hgQ' d hdl hΔ'
  have hxm : ∀ j, algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (q'.comap f)) (g j) ∈
      maximalIdeal (Localization.AtPrime (q'.comap f)) := fun j => by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (hgQ' j)
  have hreg := (regularQuotient_of_independent
    (fun j => algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (q'.comap f)) (g j))
    hxm hind2).1
  have hspan2 : Ideal.span (Set.range fun j =>
      algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (q'.comap f)) (g j)) =
      (RingHom.ker f).map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (q'.comap f))) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.mem_map_of_mem _ (hgI j)
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap]
      have hSu : IsUnit (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (q'.comap f)) S) :=
        IsLocalization.map_units _ (⟨S, hS'⟩ : (q'.comap f).primeCompl)
      have h1 : algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (q'.comap f)) z =
          ↑hSu.unit⁻¹ * algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (q'.comap f)) (S * z) := by
        rw [map_mul, ← mul_assoc, hSu.val_inv_mul, one_mul]
      rw [h1]
      refine Ideal.mul_mem_left _ _ ?_
      have h2 := Ideal.mem_map_of_mem (algebraMap (MvPolynomial (Fin m) k)
        (Localization.AtPrime (q'.comap f))) (hSI z hz)
      rwa [Ideal.map_span, ← Set.range_comp] at h2
  rw [hspan2] at hreg
  exact (hloc q').mp hreg

end LargeCharacteristic.CharZero

end
