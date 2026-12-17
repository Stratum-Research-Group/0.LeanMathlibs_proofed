import LargeCharacteristic.Excellent.Generic
import LargeCharacteristic.Descent.CompletionEquiv
import LargeCharacteristic.CharZero.MonicSystemExtendVar
import LargeCharacteristic.CharZero.CompletionFacts
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.CharZero.GenericZeroLimitIdent

noncomputable section

universe u

open IsLocalRing
open scoped ENNReal

namespace LargeCharacteristic.CharZero

section Series

theorem genericZeroLimit_maximalIdeal_eq_span (σ L : Type*) [Fintype σ] [Field L] :
    maximalIdeal (MvPowerSeries σ L) =
      Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ L)) := by
  let r := Fintype.equivFin σ
  let β := (MvPowerSeries.renameEquiv L r.symm).toRingEquiv
  have h1 := Excellent.excGeneric_map_maximalIdeal_ringEquiv β
  rw [← h1, mvPowerSeries_maximalIdeal_eq, Ideal.map_span, ← Set.range_comp]
  have h2 : (β ∘ MvPowerSeries.X : Fin (Fintype.card σ) → MvPowerSeries σ L) =
      MvPowerSeries.X ∘ r.symm := by
    funext i
    simp [β, MvPowerSeries.renameEquiv_apply, MvPowerSeries.rename_X]
  rw [h2, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

theorem genericZeroLimit_isAdicComplete (σ L : Type*) [Fintype σ] [Field L] :
    IsAdicComplete (maximalIdeal (MvPowerSeries σ L)) (MvPowerSeries σ L) := by
  rw [genericZeroLimit_maximalIdeal_eq_span]
  infer_instance

theorem genericZeroLimit_map_pow_le {K V : Type*} [Field K] [CommRing V] [IsLocalRing V] {h : ℕ}
    (φ : MvPowerSeries (Fin h) K →+* V) (hX : ∀ i, φ (MvPowerSeries.X i) ∈ maximalIdeal V)
    (n : ℕ) : (seriesMaximalIdeal (Fin h) K ^ n).map φ ≤ maximalIdeal V ^ n := by
  rw [Ideal.map_pow]
  refine Ideal.pow_right_mono ?_ n
  rw [seriesMaximalIdeal_eq, mvPowerSeries_maximalIdeal_eq, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact hX i

private theorem genericZeroLimit_extendVar_eq_rename {σ k : Type*} [Field k] [Fintype σ]
    (v : MvPowerSeries σ k) :
    LargeCharacteristic.extendVar σ k v = MvPowerSeries.rename (Option.some : σ → Option σ) v := by
  rw [MvPowerSeries.rename_eq_subst, LargeCharacteristic.extendVar, MvPowerSeries.coe_substAlgHom]
  rfl

private theorem genericZeroLimit_rename_congr {σ k τ : Type*} [Field k] (f₁ f₂ : σ → τ)
    [Filter.TendstoCofinite f₁] [Filter.TendstoCofinite f₂] (h : f₁ = f₂) (v : MvPowerSeries σ k) :
    MvPowerSeries.rename f₁ v = MvPowerSeries.rename f₂ v := by
  subst h
  rfl

theorem genericZeroLimit_inv_rename_inl {k : Type u} [Field k] [CharZero k] {σ ι : Type*}
    [Fintype σ] [Finite ι] {N : ℕ} [NeZero N] (g : Gauge N) (hg : GoodLarge g) :
    ∀ e : ℕ, Fintype.card σ + e ≤ N → ∀ f : MonicSystem (MvPowerSeries σ k) ι,
      (f.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e)).toRingHom).inv g = f.inv g
  | 0, _, f => by
    let α : MvPowerSeries σ k ≃+* MvPowerSeries (σ ⊕ Fin 0) k :=
      (MvPowerSeries.renameEquiv k (Equiv.sumEmpty σ (Fin 0)).symm).toRingEquiv
    exact MonicSystem.inv_map_ringEquiv f α (Equiv.sumEmpty σ (Fin 0)).symm g
  | e + 1, hN, f => by
    have hinv := genericZeroLimit_inv_rename_inl g hg e (by omega) f
    have hc : Fintype.card (σ ⊕ Fin e) ≤ N := by
      rw [Fintype.card_sum, Fintype.card_fin]; omega
    have hc₁ : Fintype.card (σ ⊕ Fin e) + 1 ≤ N := by
      rw [Fintype.card_sum, Fintype.card_fin]; omega
    have hinv₂ := CharZero.MonicSystem.inv_extendVar
      (f.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e)).toRingHom) g hg hc hc₁
    let q : Option (σ ⊕ Fin e) ≃ σ ⊕ Fin (e + 1) :=
      (Equiv.optionEquivSumPUnit (σ ⊕ Fin e)).trans ((Equiv.sumAssoc σ (Fin e) Unit).trans
        (Equiv.sumCongr (Equiv.refl σ)
          ((Equiv.sumCongr (Equiv.refl (Fin e)) finOneEquiv.symm).trans finSumFinEquiv)))
    have hq : ∀ s, q (some (Sum.inl s)) = Sum.inl s := fun s => by simp [q]
    let α : MvPowerSeries (Option (σ ⊕ Fin e)) k ≃+* MvPowerSeries (σ ⊕ Fin (e + 1)) k :=
      (MvPowerSeries.renameEquiv k q).toRingEquiv
    have hinv₃ := MonicSystem.inv_map_ringEquiv
      ((f.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e)).toRingHom).map
        (LargeCharacteristic.extendVar (σ ⊕ Fin e) k).toRingHom) α q g
    have hpt : ∀ v : MvPowerSeries σ k, α (LargeCharacteristic.extendVar (σ ⊕ Fin e) k
        (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e) v)) =
          MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin (e + 1)) v := fun v => by
      show MvPowerSeries.rename q _ = _
      rw [genericZeroLimit_extendVar_eq_rename, MvPowerSeries.rename_rename,
        MvPowerSeries.rename_rename]
      exact genericZeroLimit_rename_congr _ _ (funext hq) v
    have hhom : (α.toRingHom.comp (LargeCharacteristic.extendVar (σ ⊕ Fin e) k).toRingHom).comp
        (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e)).toRingHom =
          (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin (e + 1))).toRingHom :=
      RingHom.ext fun v => hpt v
    have hsys : ((f.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin e)).toRingHom).map
        (LargeCharacteristic.extendVar (σ ⊕ Fin e) k).toRingHom).map α.toRingHom =
          f.map (MvPowerSeries.rename (Sum.inl : σ → σ ⊕ Fin (e + 1))).toRingHom := by
      rw [MonicSystem.map_map, MonicSystem.map_map, hhom]
    rw [← hsys, hinv₃, hinv₂, hinv]

end Series

section Step

variable {R : Type u} [CommRing R]

theorem genericZeroLimit_inv_eq_of_isUnit (k : Type*) [Field k] [CharZero k] [Algebra k R] {ι : Type*} [Finite ι] {N : ℕ} [NeZero N] (g : Gauge N)
    (hg : GoodLarge g) (F : MonicSystem R ι) (y : Ideal R) [y.IsPrime] {h : ℕ} (z : Fin h → R)
    (hyz : y = Ideal.span (Set.range z))
    (ψy : Localization.AtPrime y →+* MvPowerSeries (Fin h) y.ResidueField)
    (hψy : LocalInvariant.IsLocalCompletion ψy)
    (hψz : ∀ j, ψy (algebraMap R (Localization.AtPrime y) (z j)) = MvPowerSeries.X j)
    {L : Type u} [Field L] [CharZero L] {e₀ : ℕ} (hN : h + e₀ ≤ N)
    (Th : R →+* MvPowerSeries (Fin h ⊕ Fin e₀) L) (hunit : ∀ a, a ∉ y → IsUnit (Th a))
    (hz : ∀ j, Th (z j) = MvPowerSeries.X (Sum.inl j)) :
    (F.map Th).inv g = (F.map (ψy.comp (algebraMap R (Localization.AtPrime y)))).inv g := by
  classical
  have : CharZero y.ResidueField :=
    genericZeroLimit_charZero_of_ringHom ((algebraMap R y.ResidueField).comp (algebraMap k R))
  have : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e₀) L))
      (MvPowerSeries (Fin h ⊕ Fin e₀) L) := genericZeroLimit_isAdicComplete _ _
  have : IsNoetherianRing (MvPowerSeries (Fin h ⊕ Fin e₀) L) := by
    have := isRegularLocalRing_mvPowerSeries (Fin h ⊕ Fin e₀) L
    infer_instance
  have : CharZero (ResidueField (MvPowerSeries (Fin h ⊕ Fin e₀) L)) :=
    genericZeroLimit_charZero_of_ringHom
      ((residue (MvPowerSeries (Fin h ⊕ Fin e₀) L)).comp MvPowerSeries.C)
  have hXmem : ∀ s, (MvPowerSeries.X s : MvPowerSeries (Fin h ⊕ Fin e₀) L) ∈
      maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e₀) L) := fun s => by
    rw [← seriesMaximalIdeal_eq]
    exact X_mem_seriesMaximalIdeal s

  have hunit' : ∀ s : y.primeCompl, IsUnit (Th s) := fun s => hunit s s.2
  let Thy : Localization.AtPrime y →+* MvPowerSeries (Fin h ⊕ Fin e₀) L :=
    IsLocalization.lift hunit'
  have hThy : ∀ a, Thy (algebraMap R (Localization.AtPrime y) a) = Th a :=
    IsLocalization.lift_eq hunit'
  have hcomp : Thy.comp (algebraMap R (Localization.AtPrime y)) = Th := RingHom.ext hThy
  have hyTh : y.map Th ≤ maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e₀) L) := by
    rw [hyz, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, hz]
    exact hXmem _
  have hmax : (maximalIdeal (Localization.AtPrime y)).map Thy ≤
      maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e₀) L) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal y (Localization.AtPrime y), Ideal.map_map,
      hcomp]
    exact hyTh
  have hpow : ∀ n : ℕ, maximalIdeal (Localization.AtPrime y) ^ n ≤
      (maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e₀) L) ^ n).comap Thy := fun n => by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hmax n

  let fam : ∀ n : ℕ, AdicCompletion (maximalIdeal (Localization.AtPrime y)) (Localization.AtPrime y) →+*
      MvPowerSeries (Fin h ⊕ Fin e₀) L ⧸ maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e₀) L) ^ n :=
    fun n => (Ideal.quotientMap _ Thy (hpow n)).comp
      (AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime y)) n).toRingHom
  have hfam : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow (maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e₀) L)) hle).comp
        (fam n) = fam m := by
    intro m n hle
    refine RingHom.ext fun w => ?_
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
      (AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime y)) n w)
    have hm : AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime y)) m w =
        Ideal.Quotient.mk _ a := by
      rw [← CompletionEquiv.factorPow_evalₐ _ hle w, ← ha, Ideal.Quotient.factorPow,
        Ideal.Quotient.factor_mk]
    simp only [fam, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← ha, hm, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.factorPow,
      Ideal.Quotient.factor_mk]
  let θ' := IsAdicComplete.liftRingHom (maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e₀) L)) fam hfam
  have hθ' : ∀ a, θ' (AdicCompletion.of (maximalIdeal (Localization.AtPrime y))
      (Localization.AtPrime y) a) = Thy a := by
    intro a
    refine (IsHausdorff.eq_iff_smodEq
      (I := maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e₀) L))).2 fun n => ?_
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
      IsAdicComplete.mk_liftRingHom]
    simp only [fam, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]
  obtain ⟨χ, hχ⟩ := excGeneric_exists_equiv hψy
  let θ : MvPowerSeries (Fin h) y.ResidueField →+* MvPowerSeries (Fin h ⊕ Fin e₀) L :=
    θ'.comp χ.symm.toRingHom
  have hθψ : ∀ a, θ (ψy a) = Thy a := fun a => by
    show θ' (χ.symm (ψy a)) = _
    rw [← hχ a, RingEquiv.symm_apply_apply, hθ']
  have hθX : ∀ i, θ (MvPowerSeries.X i) = MvPowerSeries.X (Sum.inl i) := fun i => by
    rw [← hψz i, hθψ, hThy, hz]
  have hθTh : θ.comp (ψy.comp (algebraMap R (Localization.AtPrime y))) = Th :=
    RingHom.ext fun a => by
      show θ (ψy (algebraMap R (Localization.AtPrime y) a)) = Th a
      rw [hθψ, hThy]

  obtain ⟨ic, hicres, hicc⟩ := exists_coefficientField_of_ringHom
    (D := MvPowerSeries (Fin h ⊕ Fin e₀) L) (θ.comp MvPowerSeries.C)
  let j : y.ResidueField →+* ResidueField (MvPowerSeries (Fin h ⊕ Fin e₀) L) :=
    (residue (MvPowerSeries (Fin h ⊕ Fin e₀) L)).comp (θ.comp MvPowerSeries.C)
  obtain ⟨Ψ, ⟨hΨC, hΨX, -⟩, -⟩ := substitution_existsUnique ic
    (maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e₀) L)) MvPowerSeries.X hXmem
  have hΨC' : ∀ c, Ψ (MvPowerSeries.C c) = ic c := fun c => RingHom.congr_fun hΨC c

  let r := Fintype.equivFin (Fin h ⊕ Fin e₀)
  let β := (MvPowerSeries.renameEquiv (ResidueField (MvPowerSeries (Fin h ⊕ Fin e₀) L))
    r.symm).toRingEquiv
  have hβX : ∀ i, β (MvPowerSeries.X i) = MvPowerSeries.X (r.symm i) := fun i => by
    simp [β, MvPowerSeries.renameEquiv_apply, MvPowerSeries.rename_X]
  have hβC : ∀ c, β (MvPowerSeries.C c) = MvPowerSeries.C c := fun c => by
    simp [β, MvPowerSeries.renameEquiv_apply, MvPowerSeries.rename_C]
  have hdimV : ringKrullDim (MvPowerSeries (Fin h ⊕ Fin e₀) L) =
      (Fintype.card (Fin h ⊕ Fin e₀) : WithBot ℕ∞) := ringKrullDim_mvPowerSeries _ _
  have hspanV : Ideal.span (Set.range fun i => (MvPowerSeries.X (r.symm i) :
      MvPowerSeries (Fin h ⊕ Fin e₀) L)) = maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e₀) L) := by
    rw [genericZeroLimit_maximalIdeal_eq_span, ← Function.comp_def, Set.range_comp,
      Equiv.range_eq_univ, Set.image_univ]
  have hbij' := cohen_bijective ic hicres hdimV _ hspanV (Ψ.comp β.toRingHom)
    (RingHom.ext fun c => by simp only [RingHom.comp_apply]; erw [hβC, hΨC'])
    (fun i => by simp only [RingHom.comp_apply]; erw [hβX, hΨX])
  have hΨβ : Ψ = (Ψ.comp β.toRingHom).comp β.symm.toRingHom :=
    RingHom.ext fun w => by
      show Ψ w = Ψ (β (β.symm w))
      rw [RingEquiv.apply_symm_apply]
  have hΨbij : Function.Bijective Ψ := by
    rw [hΨβ]
    exact hbij'.comp β.symm.bijective
  let Ψe := RingEquiv.ofBijective Ψ hΨbij

  let θ₂ : MvPowerSeries (Fin h) y.ResidueField →+* MvPowerSeries (Fin h ⊕ Fin e₀) L :=
    Ψ.comp ((MvPowerSeries.rename (Sum.inl : Fin h → Fin h ⊕ Fin e₀)).toRingHom.comp
      (MvPowerSeries.map j))
  have hθ₂X : ∀ i, θ₂ (MvPowerSeries.X i) = MvPowerSeries.X (Sum.inl i) := fun i => by
    show Ψ (MvPowerSeries.rename _ (MvPowerSeries.map j (MvPowerSeries.X i))) = _
    rw [MvPowerSeries.map_X, MvPowerSeries.rename_X, hΨX]
  have hθ₂C : θ₂.comp MvPowerSeries.C = θ.comp MvPowerSeries.C := RingHom.ext fun c => by
    show Ψ (MvPowerSeries.rename _ (MvPowerSeries.map j (MvPowerSeries.C c))) = θ (MvPowerSeries.C c)
    rw [MvPowerSeries.map_C, MvPowerSeries.rename_C, hΨC']
    exact hicc c
  obtain ⟨Φ₀, -, huniq⟩ := substitution_existsUnique (θ.comp MvPowerSeries.C)
    (maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e₀) L))
    (fun i : Fin h => (MvPowerSeries.X (Sum.inl i) : MvPowerSeries (Fin h ⊕ Fin e₀) L))
    (fun i => hXmem _)
  have hθθ₂ : θ = θ₂ := by
    have h1 := huniq θ ⟨rfl, hθX, genericZeroLimit_map_pow_le θ fun i => by rw [hθX]; exact hXmem _⟩
    have h2 := huniq θ₂ ⟨hθ₂C, hθ₂X,
      genericZeroLimit_map_pow_le θ₂ fun i => by rw [hθ₂X]; exact hXmem _⟩
    rw [h1, h2]

  have hcard : Fintype.card (Fin h) ≤ N := by rw [Fintype.card_fin]; omega
  have hcard' : Fintype.card (Fin h) + e₀ ≤ N := by rw [Fintype.card_fin]; exact hN
  set G := F.map (ψy.comp (algebraMap R (Localization.AtPrime y))) with hG
  have hsys : F.map Th = ((G.map (MvPowerSeries.map j)).map
      (MvPowerSeries.rename (Sum.inl : Fin h → Fin h ⊕ Fin e₀)).toRingHom).map Ψe.toRingHom := by
    rw [MonicSystem.map_map, MonicSystem.map_map, hG, MonicSystem.map_map]
    rw [← hθTh, hθθ₂]
    rfl
  rw [hsys, MonicSystem.inv_map_ringEquiv _ Ψe (Equiv.refl _) g,
    genericZeroLimit_inv_rename_inl g hg e₀ hcard',
    CharZero.MonicSystem.inv_map_of_ringHom G g hg hcard j]

end Step

end LargeCharacteristic.CharZero

end
