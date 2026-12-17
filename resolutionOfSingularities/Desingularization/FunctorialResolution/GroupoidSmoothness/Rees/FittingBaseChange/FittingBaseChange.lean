import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingIdealBaseChangeCondition
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FiniteGenerationOfNormalBirees
import Desingularization.FunctorialResolution.FormalTubes.FittingBaseChange
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open Polynomial TensorProduct

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingBaseChange

open Desingularization.FunctorialResolution.FormalTubes

section
variable {R : Type u} [CommRing R]

lemma fittingIdeal_le_of_linearEquiv {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (j : ℕ) : fittingIdeal R M j ≤ fittingIdeal R N j := by
  rw [fittingIdeal.eq_1, fittingIdeal.eq_1]
  refine iSup_le fun n => iSup_le fun m => iSup_le fun hm => ?_
  refine le_iSup_of_le n (le_iSup_of_le (fun i => e (m i)) (le_iSup_of_le ?_ ?_))
  · rw [show (Set.range fun i => e (m i)) = (e : M →ₗ[R] N) '' Set.range m from Set.range_comp _ _,
      ← Submodule.map_span, hm, Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  · apply Ideal.span_mono
    rintro x ⟨r, c, hr, rfl⟩
    refine ⟨r, c, fun a => ?_, rfl⟩
    have h := congrArg e (hr a)
    simpa [map_sum, map_smul] using h

lemma fittingIdeal_eq_of_linearEquiv {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (j : ℕ) : fittingIdeal R M j = fittingIdeal R N j := by
  exact le_antisymm (fittingIdeal_le_of_linearEquiv e j) (fittingIdeal_le_of_linearEquiv e.symm j)

private lemma rowMinorsIdeal_append_zero {n l p : ℕ} (P : (Fin n → R) → Prop) :
    rowMinorsIdeal (fun t : Fin (n + l) → R => P (fun i => t (Fin.castAdd l i)) ∧ ∀ i, t (Fin.natAdd n i) = 0) p =
      rowMinorsIdeal P p := by
  rw [rowMinorsIdeal.eq_1, rowMinorsIdeal.eq_1]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨r, c, hr, rfl⟩
    by_cases hc : ∀ b, (c b : ℕ) < n
    · apply Ideal.subset_span
      have hcb : ∀ b, Fin.castAdd l (⟨c b, hc b⟩ : Fin n) = c b := fun b => Fin.ext rfl
      refine ⟨fun a i => r a (Fin.castAdd l i), ⟨fun b => ⟨c b, hc b⟩, fun x y h => c.injective
        (Fin.ext (by simpa using congrArg Fin.val h))⟩, fun a => (hr a).1, ?_⟩
      rfl
    · simp only [not_forall, not_lt] at hc
      obtain ⟨b, hb⟩ := hc
      have hlt := (c b).isLt
      have hcb : c b = Fin.natAdd n ⟨c b - n, by omega⟩ := Fin.ext (by simp; omega)
      rw [Matrix.det_eq_zero_of_column_eq_zero b (fun a => by
        simp only [Matrix.of_apply]; rw [hcb]; exact (hr a).2 _)]
      exact zero_mem _
  · rw [Ideal.span_le]
    rintro x ⟨r, c, hr, rfl⟩
    apply Ideal.subset_span
    refine ⟨fun a => Fin.append (r a) 0, ⟨fun b => Fin.castAdd l (c b), fun x y h => c.injective (Fin.castAdd_injective _ _ h)⟩, fun a => ⟨?_, fun i => ?_⟩, ?_⟩
    · simpa [Fin.append_left] using hr a
    · simp [Fin.append_right]
    · congr 1
      ext a b
      show r a (c b) = Fin.append (r a) 0 (Fin.castAdd l (c b))
      rw [Fin.append_left]

lemma fittingIdeal_prod_free (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] (D l : ℕ) :
    fittingIdeal R (N × (Fin l → R)) (D + l) = fittingIdeal R N D := by
  have hind := fittingIdeal_eq_minorsIdeal_of_span_eq_top
  unfold FittingIdealIndependence at hind
  obtain ⟨n, m, hm⟩ := Module.Finite.exists_fin (R := R) (M := N)
  let g : Fin (n + l) → N × (Fin l → R) :=
    Fin.append (fun i => ((m i, 0) : N × (Fin l → R))) (fun i => ((0, Pi.single i 1) : N × (Fin l → R)))
  have hg : Submodule.span R (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, v⟩ -
    have hx : x ∈ Submodule.span R (Set.range m) := hm ▸ Submodule.mem_top
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨Fin.append a v, ?_⟩
    rw [Fin.sum_univ_add]
    ext i
    · simp [g, Fin.append_left, Fin.append_right, Prod.fst_sum]
    · simp [g, Fin.append_left, Fin.append_right, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hind R _ (D + l) (n + l) g hg, hind R N D n m hm, minorsIdeal_eq_rowMinorsIdeal,
    minorsIdeal_eq_rowMinorsIdeal, Nat.add_sub_add_right,
    ← rowMinorsIdeal_append_zero (n := n) (l := l) (fun t : Fin n → R => ∑ i, t i • m i = 0)]
  congr 1
  funext t
  apply propext
  rw [Fin.sum_univ_add]
  simp only [g, Fin.append_left, Fin.append_right, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sum,
    Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_zero, Finset.sum_const_zero,
    add_zero, zero_add]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i => ?_⟩
    have := congrFun h2 i
    simpa [Finset.sum_apply, Pi.single_apply] using this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    funext i
    simp [Finset.sum_apply, Pi.single_apply, h2]

end

section
open KaehlerDifferential

lemma fittingIdeal_kaehlerDifferential_of_formallySmooth_basis {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] [Algebra.FormallySmooth S T] (l : ℕ)
    (b : Module.Basis (Fin l) T Ω[T⁄S]) [Module.Finite S Ω[S⁄R]] (D : ℕ) :
    fittingIdeal T Ω[T⁄R] (D + l) = (fittingIdeal S Ω[S⁄R] D).map (algebraMap S T) := by
  classical
  have hbc := fittingIdeal_baseChange
  unfold FittingIdealBaseChange at hbc
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange R S T) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  have hex := KaehlerDifferential.exact_mapBaseChange_map R S T
  have hsurj : Function.Surjective (KaehlerDifferential.map R S T T) :=
    KaehlerDifferential.map_surjective R S T
  haveI : Module.Projective T Ω[T⁄S] := Module.Projective.of_basis b
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (KaehlerDifferential.map R S T T) LinearMap.id hsurj
  let e := ((hex.splitSurjectiveEquiv hinj) ⟨s, hs⟩).1
  let e' := e.trans (LinearEquiv.prodCongr (LinearEquiv.refl T _) b.equivFun)
  rw [fittingIdeal_eq_of_linearEquiv e', fittingIdeal_prod_free, hbc S T Ω[S⁄R] D inferInstance]

end

section
open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB]
  [Algebra B KB] [Algebra A B]

lemma isIntegralOverIdeal_map (φK : K →+* KB)
    (hφK : φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) (I : Ideal A) (x : K)
    (h : IsIntegralOverIdeal I x) : IsIntegralOverIdeal (I.map (algebraMap A B)) (φK x) := by
  obtain ⟨n, a, ha, hx⟩ := h
  refine ⟨n, fun i => algebraMap A B (a i), fun i => ?_, ?_⟩
  · rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (ha i)
  · have hφ : ∀ c : A, φK (algebraMap A K c) = algebraMap B KB (algebraMap A B c) := fun c => by
      simpa using RingHom.congr_fun hφK c
    have := congrArg φK hx
    simpa [map_add, map_sum, map_mul, map_pow, hφ] using this

lemma map_mem_reesGradedPiece_baseChange (φK : K →+* KB)
    (hφK : φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) {𝔠 IS : Ideal A}
    {Q : BigradedData A K} {QB : BigradedData B KB} (hQ : IsReesData Q 𝔠 IS)
    (hQB : IsReesData QB (𝔠.map (algebraMap A B)) (IS.map (algebraMap A B))) {ν : ℕ × ℕ} {x : K}
    (hx : x ∈ Q.piece ν) : φK x ∈ QB.piece ν := by
  have hxI : IsIntegralOverIdeal (𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2) x := by
    have h := hQ.2 ν
    have hx' : x ∈ (Q.piece ν : Set K) := hx
    rw [h] at hx'
    exact hx'
  have hmap := isIntegralOverIdeal_map φK hφK _ x hxI
  rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow] at hmap
  have h := hQB.2 ν
  have : φK x ∈ (QB.piece ν : Set KB) := by
    rw [h]
    exact hmap
  exact this

end

set_option maxHeartbeats 2000000 in
open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees in
theorem chart_fittingIdeal_smooth_base_change : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdealSmoothBaseChange.{u} := by
  unfold ChartFittingIdealSmoothBaseChange
  intro k _ _ A K B KB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l hfree hrank φK hφK 𝔠 IS Q QB hQ hQB n n' m₁ m₂ h₁ h₂
    h₁B h₂B ψ hψgen hψA D
  classical
  have hrees := rees_baseChange_smooth
  unfold ReesCommutesWithBaseChange at hrees
  obtain ⟨Φ, hΦ⟩ := hrees k A K B KB φK hφK 𝔠 IS Q QB hQ hQB
  have hmem : ∀ {ν : ℕ × ℕ} {x : K}, x ∈ Q.piece ν → φK x ∈ QB.piece ν := fun hx =>
    map_mem_reesGradedPiece_baseChange φK hφK hQ hQB hx
  
  letI : Algebra Q.bigradedAlgebra QB.bigradedAlgebra :=
    (Φ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := A) (A := B)).toRingHom).toAlgebra
  have hRgen : ∀ {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) (hxB : φK x ∈ QB.piece ν),
      algebraMap Q.bigradedAlgebra QB.bigradedAlgebra (Q.generator hx) = QB.generator hxB := by
    intro ν x hx hxB
    apply Subtype.ext
    show ((Φ ((1 : B) ⊗ₜ[A] Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) = _
    rw [hΦ]
    simp [BigradedData.generator, bigradedMonomial]
  letI : Algebra A QB.bigradedAlgebra := ((algebraMap B QB.bigradedAlgebra).comp (algebraMap A B)).toAlgebra
  haveI : IsScalarTower A B QB.bigradedAlgebra := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A Q.bigradedAlgebra QB.bigradedAlgebra := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap B QB.bigradedAlgebra (algebraMap A B a) =
      Φ (Algebra.TensorProduct.includeRight (algebraMap A Q.bigradedAlgebra a))
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A B (TensorProduct A B Q.bigradedAlgebra),
      AlgEquiv.commutes]
  haveI hp1 : Algebra.IsPushout A B Q.bigradedAlgebra QB.bigradedAlgebra :=
    ⟨IsBaseChange.of_equiv Φ.toLinearEquiv (fun x => rfl)⟩
  haveI : Algebra.IsPushout A Q.bigradedAlgebra B QB.bigradedAlgebra := hp1.symm
  
  letI : Algebra (Q.Chart h₁ h₂) (QB.Chart h₁B h₂B) := ψ.toAlgebra
  letI : SMul (Q.Chart h₁ h₂) (QB.Chart h₁B h₂B) := Algebra.toSMul
  haveI : IsScalarTower A B (QB.Chart h₁B h₂B) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A QB.bigradedAlgebra (QB.Chart h₁B h₂B),
      IsScalarTower.algebraMap_apply B QB.bigradedAlgebra (QB.Chart h₁B h₂B)]
    rfl
  haveI : IsScalarTower A (Q.Chart h₁ h₂) (QB.Chart h₁B h₂B) :=
    IsScalarTower.of_algebraMap_eq fun a => (hψA a).symm
  have hψR : ∀ z : Q.bigradedAlgebra, ψ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) z) =
      algebraMap QB.bigradedAlgebra (QB.Chart h₁B h₂B) (algebraMap Q.bigradedAlgebra QB.bigradedAlgebra z) := by
    rintro ⟨z, hz⟩
    have hz' : z ∈ Algebra.adjoin A
        {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ f = bigradedMonomial ν x} := hz
    induction hz' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨ν, y, hy, rfl⟩ := hx
      exact (hψgen ν y hy (hmem hy)).trans (congrArg _ (hRgen hy (hmem hy))).symm
    | algebraMap a =>
      show ψ (algebraMap _ _ (algebraMap A Q.bigradedAlgebra a)) =
        algebraMap _ _ (algebraMap Q.bigradedAlgebra QB.bigradedAlgebra (algebraMap A Q.bigradedAlgebra a))
      rw [← IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂), hψA,
        ← IsScalarTower.algebraMap_apply A Q.bigradedAlgebra QB.bigradedAlgebra,
        ← IsScalarTower.algebraMap_apply A QB.bigradedAlgebra (QB.Chart h₁B h₂B)]
      rfl
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, hz⟩ : Q.bigradedAlgebra) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [e, RingHom.map_add, RingHom.map_add, RingHom.map_add, RingHom.map_add]
      exact congrArg₂ (· + ·) (ihx hx) (ihy hy)
    | mul x y hx hy ihx ihy =>
      have e : (⟨x * y, hz⟩ : Q.bigradedAlgebra) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [e, map_mul, map_mul, map_mul, map_mul]
      exact congrArg₂ (· * ·) (ihx hx) (ihy hy)
  haveI : IsScalarTower Q.bigradedAlgebra (Q.Chart h₁ h₂) (QB.Chart h₁B h₂B) :=
    IsScalarTower.of_algebraMap_eq fun z => (hψR z).symm
  have hgB : algebraMap Q.bigradedAlgebra QB.bigradedAlgebra (Q.generator h₁ * Q.generator h₂) =
      QB.generator h₁B * QB.generator h₂B := by
    rw [map_mul, hRgen h₁ h₁B, hRgen h₂ h₂B]
  haveI : IsLocalization (Algebra.algebraMapSubmonoid QB.bigradedAlgebra
      (Submonoid.powers (Q.generator h₁ * Q.generator h₂))) (QB.Chart h₁B h₂B) := by
    have hs : Algebra.algebraMapSubmonoid QB.bigradedAlgebra (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) =
        Submonoid.powers (QB.generator h₁B * QB.generator h₂B) := by
      rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
      exact congrArg Submonoid.powers hgB
    rw [hs]
    exact (inferInstance : IsLocalization.Away (QB.generator h₁B * QB.generator h₂B)
      (Localization.Away (QB.generator h₁B * QB.generator h₂B)))
  haveI : Algebra.IsPushout Q.bigradedAlgebra QB.bigradedAlgebra (Q.Chart h₁ h₂) (QB.Chart h₁B h₂B) :=
    Algebra.isPushout_of_isLocalization (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) (Q.Chart h₁ h₂)
      QB.bigradedAlgebra (QB.Chart h₁B h₂B)
  haveI hpush : Algebra.IsPushout A (Q.Chart h₁ h₂) B (QB.Chart h₁B h₂B) :=
    (Algebra.IsPushout.comp_iff A Q.bigradedAlgebra B QB.bigradedAlgebra (T := Q.Chart h₁ h₂)
      (T' := QB.Chart h₁B h₂B)).2 (Algebra.IsPushout.symm inferInstance)
  rcases subsingleton_or_nontrivial B with hB | hB
  · haveI : Subsingleton (QB.Chart h₁B h₂B) := by
      refine subsingleton_of_zero_eq_one ?_
      rw [← map_zero (algebraMap B (QB.Chart h₁B h₂B)), ← map_one (algebraMap B (QB.Chart h₁B h₂B)),
        Subsingleton.elim (0 : B) 1]
    exact Subsingleton.elim _ _
  haveI := hfree
  let bB : Module.Basis (Fin l) B Ω[B⁄A] := Module.finBasisOfFinrankEq B Ω[B⁄A] hrank
  let bT : Module.Basis (Fin l) (QB.Chart h₁B h₂B) Ω[QB.Chart h₁B h₂B⁄Q.Chart h₁ h₂] :=
    (Algebra.TensorProduct.basis (QB.Chart h₁B h₂B) bB).map
      (KaehlerDifferential.tensorKaehlerEquiv A (Q.Chart h₁ h₂) B (QB.Chart h₁B h₂B))
  haveI : Algebra.FormallySmooth (Q.Chart h₁ h₂) (QB.Chart h₁B h₂B) :=
    Algebra.FormallySmooth.of_equiv (Algebra.IsPushout.equiv A (Q.Chart h₁ h₂) B (QB.Chart h₁B h₂B))
  
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI : Algebra (Polynomial k) (Q.Chart h₁ h₂) :=
    (Polynomial.aeval (Q.chartParameter h₁ h₂)).toRingHom.toAlgebra
  letI : Algebra k (QB.Chart h₁B h₂B) := ((algebraMap B (QB.Chart h₁B h₂B)).comp (algebraMap k B)).toAlgebra
  letI : Algebra (Polynomial k) (QB.Chart h₁B h₂B) :=
    (Polynomial.aeval (QB.chartParameter h₁B h₂B)).toRingHom.toAlgebra
  have hψk : ∀ c : k, ψ (algebraMap k (Q.Chart h₁ h₂) c) = algebraMap k (QB.Chart h₁B h₂B) c := fun c => by
    show ψ (algebraMap A _ (algebraMap k A c)) = algebraMap B _ (algebraMap k B c)
    rw [hψA, IsScalarTower.algebraMap_apply k A B]
  have hinv : ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) =
      IsLocalization.Away.invSelf (S := QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B) := by
    have h1 := congrArg ψ (IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂))
    rw [map_mul, map_one, map_mul (algebraMap _ _), map_mul ψ, hψgen _ _ h₁ h₁B, hψgen _ _ h₂ h₂B,
      ← map_mul] at h1
    have h2 := IsLocalization.Away.mul_invSelf (S := QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B)
    calc ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂))
        = ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) *
          (algebraMap _ (QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B) *
            IsLocalization.Away.invSelf (S := QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B)) := by
          rw [h2, mul_one]
      _ = (algebraMap _ (QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B) *
            ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂))) *
            IsLocalization.Away.invSelf (S := QB.Chart h₁B h₂B) (QB.generator h₁B * QB.generator h₂B) := by ring
      _ = _ := by rw [h1, one_mul]
  have hψt : ψ (Q.chartParameter h₁ h₂) = QB.chartParameter h₁B h₂B := by
    rw [BigradedData.chartParameter.eq_1, BigradedData.chartParameter.eq_1, map_mul, map_mul (algebraMap _ _),
      map_mul ψ, hinv, hψgen _ _ h₁ h₁B, hψgen _ _ _ (hmem _), map_mul (algebraMap _ _)]
    exact Q.piece_step 0 n' h₂
  haveI : IsScalarTower (Polynomial k) (Q.Chart h₁ h₂) (QB.Chart h₁B h₂B) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      show Polynomial.aeval (QB.chartParameter h₁B h₂B) p = ψ (Polynomial.aeval (Q.chartParameter h₁ h₂) p)
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hψt]
      congr 1
      exact RingHom.ext fun c => (hψk c).symm
  
  haveI : Algebra.FiniteType A Q.bigradedAlgebra := by
    have hfg := normalBirees_fg
    unfold ReesFiniteType at hfg
    exact (Subalgebra.fg_iff_finiteType _).1 (hfg k A K 𝔠 IS Q hQ)
  haveI : Algebra.FinitePresentation Q.bigradedAlgebra (Q.Chart h₁ h₂) :=
    IsLocalization.Away.finitePresentation (Q.generator h₁ * Q.generator h₂)
  haveI : IsScalarTower k A (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType A (Q.Chart h₁ h₂) := Algebra.FiniteType.trans (S := Q.bigradedAlgebra)
    inferInstance inferInstance
  haveI : Algebra.FiniteType k (Q.Chart h₁ h₂) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  haveI : IsScalarTower k (Polynomial k) (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap k _ c = Polynomial.aeval (Q.chartParameter h₁ h₂) (algebraMap k (Polynomial k) c)
    rw [Polynomial.algebraMap_eq, Polynomial.aeval_C]
  haveI : Algebra.FiniteType (Polynomial k) (Q.Chart h₁ h₂) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (Polynomial k) (Q.Chart h₁ h₂)
  have hfit := fittingIdeal_kaehlerDifferential_of_formallySmooth_basis (R := Polynomial k)
    (S := Q.Chart h₁ h₂) (T := QB.Chart h₁B h₂B) l bT D
  show Ideal.map ψ (Ideal.span {Q.chartParameter h₁ h₂} *
      fittingIdeal (Q.Chart h₁ h₂) Ω[Q.Chart h₁ h₂⁄Polynomial k] D) =
    Ideal.span {QB.chartParameter h₁B h₂B} * fittingIdeal (QB.Chart h₁B h₂B) Ω[QB.Chart h₁B h₂B⁄Polynomial k] (D + l)
  rw [hfit, Ideal.map_mul, Ideal.map_span, Set.image_singleton, hψt]
  rfl

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingBaseChange

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

theorem chart_fittingIdeal_smooth_base_change : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdealSmoothBaseChange.{u} := by
  exact Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingBaseChange.chart_fittingIdeal_smooth_base_change

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
