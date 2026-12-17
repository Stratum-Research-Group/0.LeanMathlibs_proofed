import LargeCharacteristic.Foundations.PBasisCompletion
import LargeCharacteristic.Foundations.PBasisFacts
import LargeCharacteristic.Foundations.PowerSeriesRing
import LargeCharacteristic.Foundations.DerivationCompletion
import LargeCharacteristic.Foundations.JacobianPrime
import LargeCharacteristic.Foundations.RegularQuotient
import LargeCharacteristic.TaylorExistence

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

theorem formalFibreCore_isRegularRing {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {ι : Type*} {b : ι → k} (hb : IsPBasis p b) (m : ℕ) (q : Ideal (MvPolynomial (Fin m) k))
    [q.IsPrime] :
    ∃ n : ℕ, IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime q))
        (Localization.AtPrime q)) ∧
      ∀ (Y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))
        [Y.IsPrime], (Y.height : WithBot ℕ∞) +
          ringKrullDim (AdicCompletion (maximalIdeal (Localization.AtPrime q))
            (Localization.AtPrime q) ⧸ Y) = n := by
  classical
  have hBZ := PBasis.isPBasis_mvPolynomial hb (Fin m)
  obtain ⟨B₀, hB₀⟩ := hBZ.exists_residueField_isPBasis q
  have hfin := hBZ.finite_compl_of_residueField_isPBasis q B₀ hB₀
  obtain ⟨φ, -⟩ := hBZ.exists_adicCompletion_equiv q B₀ hB₀
  have : Fintype (B₀ᶜ : Set (ι ⊕ Fin m)) := hfin.fintype
  have hreg : IsRegularRing (MvPowerSeries (B₀ᶜ : Set (ι ⊕ Fin m)) q.ResidueField) :=
    mvPowerSeries_isRegularRing _
  refine ⟨Fintype.card (B₀ᶜ : Set (ι ⊕ Fin m)), IsRegularRing.of_ringEquiv φ.symm, ?_⟩
  intro Y _
  have hY : (Y.comap φ.symm).IsPrime := Ideal.comap_isPrime _ _
  have h1 := mvPowerSeries_height_add_ringKrullDim_quotient (k := q.ResidueField)
    (B₀ᶜ : Set (ι ⊕ Fin m)) (Y.comap φ.symm)
  rw [RingEquiv.height_comap] at h1
  have hmap : Y.comap φ.symm = Y.map (φ : _ →+* MvPowerSeries (B₀ᶜ : Set (ι ⊕ Fin m)) q.ResidueField) :=
    (Ideal.map_comap_of_equiv φ).symm ▸ rfl
  rw [← h1, ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv Y (Y.comap φ.symm) φ hmap)]

private lemma formalFibreCore_extend {k : Type*} [Field k] (m : ℕ)
    (q : Ideal (MvPolynomial (Fin m) k)) [q.IsPrime]
    (d : MvPolynomial (Fin m) k →+ MvPolynomial (Fin m) k) (hd : ∀ a b, d (a * b) = a * d b + b * d a) :
    ∃ D : AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) →+
        AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q),
      (∀ a b, D (a * b) = a * D b + b * D a) ∧
      ∀ x, D (algebraMap (MvPolynomial (Fin m) k)
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) x) =
        algebraMap (MvPolynomial (Fin m) k)
          (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) (d x) := by
  obtain ⟨d₁, hd₁l, hd₁⟩ := derivationCompletion_exists_localization_addMonoidHom q.primeCompl
    (Localization.AtPrime q) d hd
  obtain ⟨d₂, hd₂l, hd₂⟩ := derivationCompletion_exists_adicCompletion_addMonoidHom
    (maximalIdeal (Localization.AtPrime q)) d₁ hd₁l
  refine ⟨d₂, hd₂l, fun x => ?_⟩
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin m) k) (Localization.AtPrime q),
    IsScalarTower.algebraMap_apply (MvPolynomial (Fin m) k) (Localization.AtPrime q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) (d x),
    hd₂, hd₁]

private lemma formalFibreCore_descend {S : Type*} [CommRing S] (I : Ideal S) (δ : S →+ S)
    (hδ : ∀ a b, δ (a * b) = a * δ b + b * δ a) (hI : ∀ z ∈ I, δ z ∈ I) :
    ∃ δ' : S ⧸ I →+ S ⧸ I, (∀ a b, δ' (a * b) = a * δ' b + b * δ' a) ∧
      ∀ z, δ' (Ideal.Quotient.mk I z) = Ideal.Quotient.mk I (δ z) := by
  let δ' : S ⧸ I →+ S ⧸ I := QuotientAddGroup.lift I.toAddSubgroup
    ((Ideal.Quotient.mk I).toAddMonoidHom.comp δ) (fun z hz => by
      show Ideal.Quotient.mk I (δ z) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI z hz))
  have hv : ∀ z, δ' (Ideal.Quotient.mk I z) = Ideal.Quotient.mk I (δ z) := fun z => rfl
  refine ⟨δ', fun a b => ?_, hv⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, hv, hv, hv, hδ, map_add, map_mul, map_mul]

private lemma formalFibreCore_correct {S κ B : Type*} [CommRing S] [Fintype B] [DecidableEq B]
    (x : B → S) (e : B → κ) (DY : κ → S →+ S)
    (hDYl : ∀ i a c, DY i (a * c) = a * DY i c + c * DY i a)
    (hN : IsUnit (Matrix.of fun i j : B => DY (e i) (x j)).det) :
    ∃ δ : κ → (S ⧸ Ideal.span (Set.range x) →+ S ⧸ Ideal.span (Set.range x)),
      (∀ i a c, δ i (a * c) = a * δ i c + c * δ i a) ∧
      ∀ i z, (∀ i', DY (e i') z = 0) →
        δ i (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (DY i z) := by
  obtain ⟨N, hNdef⟩ : ∃ N : Matrix B B S, N = Matrix.of fun i j => DY (e i) (x j) := ⟨_, rfl⟩
  rw [← hNdef] at hN
  obtain ⟨c, hcdef⟩ : ∃ c : κ → B → S,
      c = fun i => Matrix.vecMul (fun j => DY i (x j)) N⁻¹ := ⟨_, rfl⟩
  have hc : ∀ i j, ∑ i' : B, c i i' * DY (e i') (x j) = DY i (x j) := by
    intro i j
    have h := congrFun (Matrix.vecMul_vecMul (fun j => DY i (x j)) N⁻¹ N) j
    rw [Matrix.nonsing_inv_mul N hN, Matrix.vecMul_one] at h
    rw [← h]
    simp [Matrix.vecMul, dotProduct, hNdef, hcdef]
  obtain ⟨d', hd'def⟩ : ∃ d' : κ → S →+ S,
      d' = fun i => DY i - ∑ i' : B, (AddMonoidHom.mulLeft (c i i')).comp (DY (e i')) := ⟨_, rfl⟩
  have hd'apply : ∀ i z, d' i z = DY i z - ∑ i' : B, c i i' * DY (e i') z := by
    intro i z
    simp [hd'def]
  have hd'l : ∀ i a c', d' i (a * c') = a * d' i c' + c' * d' i a := by
    intro i a c'
    rw [hd'apply, hd'apply, hd'apply, hDYl]
    simp only [hDYl, mul_add, Finset.mul_sum, mul_sub, Finset.sum_add_distrib]
    ring_nf
  have hd'x : ∀ i j, d' i (x j) = 0 := by
    intro i j
    rw [hd'apply, hc, sub_self]
  have hd'I : ∀ i, ∀ z ∈ Ideal.span (Set.range x), d' i z ∈ Ideal.span (Set.range x) := by
    intro i z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      rw [hd'x]
      exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul a u hu ih =>
      rw [smul_eq_mul, hd'l]
      exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hu)
  choose δ hδl hδ using fun i => formalFibreCore_descend _ (d' i) (hd'l i) (hd'I i)
  refine ⟨δ, hδl, fun i z hz => ?_⟩
  rw [hδ, hd'apply]
  simp [hz]

private lemma formalFibreCore_map_det {n R S : Type*} [Fintype n] [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix n n R) (i₁ i₂ : DecidableEq n) :
    f (@Matrix.det n i₁ _ R _ M) = @Matrix.det n i₂ _ S _ (f.mapMatrix M) := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  exact RingHom.map_det f M

open scoped Classical in

private lemma formalFibreCore_fibre_abstract {k : Type*} [Field k] {ι : Type*} (m : ℕ)
    {H : Type*} [CommRing H] [Algebra (MvPolynomial (Fin m) k) H] [IsRegularRing H]
    (d : ι ⊕ Fin m → MvPolynomial (Fin m) k →+ MvPolynomial (Fin m) k)
    (dD : ι ⊕ Fin m → Derivation ℤ (MvPolynomial (Fin m) k) (MvPolynomial (Fin m) k))
    (hdD : ∀ i z, dD i z = d i z) (b : ι ⊕ Fin m → MvPolynomial (Fin m) k)
    (hd : ∀ i j, d i (b j) = if j = i then 1 else 0)
    (D : ι ⊕ Fin m → H →+ H) (hDl : ∀ i a c, D i (a * c) = a * D i c + c * D i a)
    (hD : ∀ i z, D i (algebraMap (MvPolynomial (Fin m) k) H z) =
      algebraMap (MvPolynomial (Fin m) k) H (d i z))
    (r : Ideal (MvPolynomial (Fin m) k)) [r.IsPrime] (B₁ : Finset (ι ⊕ Fin m))
    (g : B₁ → MvPolynomial (Fin m) k) (hgr : ∀ j, g j ∈ r)
    (hspan : Ideal.span (Set.range fun j => algebraMap (MvPolynomial (Fin m) k)
      (Localization.AtPrime r) (g j)) = maximalIdeal (Localization.AtPrime r))
    (hdet : ∀ inst : DecidableEq B₁,
      @Matrix.det B₁ inst _ _ _ (Matrix.of fun i j : B₁ => dD i (g j)) ∉ r)
    (Y : Ideal H) [Y.IsPrime] (hY : Y.comap (algebraMap (MvPolynomial (Fin m) k) H) = r) :
    IsRegularLocalRing (Localization.AtPrime Y ⧸
        r.map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y))) ∧
      ringKrullDim (Localization.AtPrime Y ⧸
        r.map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y))) +
          (B₁.card : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime Y) ∧
      ∃ δ : {j // j ∉ B₁} → (Localization.AtPrime Y ⧸
          r.map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y)) →+
        Localization.AtPrime Y ⧸
          r.map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y))),
        (∀ i a c, δ i (a * c) = a * δ i c + c * δ i a) ∧
        ∀ i j : {j // j ∉ B₁}, δ i (Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin m) k)
          (Localization.AtPrime Y) (b (j : ι ⊕ Fin m)))) = if j = i then 1 else 0 := by
  obtain ⟨G, hGdef⟩ : ∃ G : B₁ → H, G = fun j => algebraMap (MvPolynomial (Fin m) k) _ (g j) :=
    ⟨_, rfl⟩
  have hG : ∀ j, G j ∈ Y := fun j => by
    simp only [hGdef]
    rw [← Ideal.mem_comap, hY]; exact hgr j
  have hdetH : (Matrix.of fun i j : B₁ => D i (G j)).det ∉ Y := by
    have h1 := hdet inferInstance
    rw [← hY, Ideal.mem_comap, RingHom.map_det] at h1
    have hM : (Matrix.of fun i j : B₁ => D i (G j)) = (algebraMap (MvPolynomial (Fin m) k)
        H).mapMatrix
          (Matrix.of fun i j : B₁ => dD i (g j)) := by
      refine Matrix.ext fun i j => ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hGdef]
      rw [hD, hdD]
    rw [hM]
    exact h1
  have hind : ∀ a : B₁ → Localization.AtPrime Y,
      ∑ j, a j * algebraMap _ (Localization.AtPrime Y) (G j) ∈
        maximalIdeal (Localization.AtPrime Y) ^ 2 → ∀ j, a j ∈ maximalIdeal (Localization.AtPrime Y) :=
    regularQuotient_independent_of_derivation Y G hG (fun i : B₁ => D i) (fun i => hDl i)
      hdetH
  obtain ⟨x, hxdef⟩ : ∃ x : B₁ → Localization.AtPrime Y,
      x = fun j => algebraMap _ (Localization.AtPrime Y) (G j) := ⟨_, rfl⟩
  have hind' : ∀ a : B₁ → Localization.AtPrime Y, ∑ j, a j * x j ∈
      maximalIdeal (Localization.AtPrime Y) ^ 2 → ∀ j, a j ∈ maximalIdeal (Localization.AtPrime Y) := by
    simp only [hxdef]; exact hind
  have hx : ∀ j, x j ∈ maximalIdeal (Localization.AtPrime Y) := fun j => by
    simp only [hxdef]
    have h := Ideal.mem_map_of_mem (algebraMap _ (Localization.AtPrime Y)) (hG j)
    rwa [Localization.AtPrime.map_eq_maximalIdeal] at h
  obtain ⟨hreg, hdimY⟩ := regularQuotient_of_independent x hx hind'
  have hxalg : ∀ j, x j = algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y) (g j) :=
    fun j => by simp only [hxdef, hGdef]; exact (IsScalarTower.algebraMap_apply _ _ _ _).symm
  have hunit : ∀ s : r.primeCompl,
      IsUnit (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y) s) := by
    rintro ⟨s, hs⟩
    have hs' : algebraMap (MvPolynomial (Fin m) k)
        (H) s ∈
          Y.primeCompl := by
      intro h
      have h' : s ∈ Y.comap (algebraMap (MvPolynomial (Fin m) k)
        (H)) := h
      rw [hY] at h'
      exact hs h'
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin m) k)
      (H)]
    exact IsLocalization.map_units (Localization.AtPrime Y) (⟨_, hs'⟩ : Y.primeCompl)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Localization.AtPrime r →+* Localization.AtPrime Y,
      ψ = IsLocalization.lift (M := r.primeCompl) (S := Localization.AtPrime r) hunit := ⟨_, rfl⟩
  have hspanY : Ideal.span (Set.range x) =
      r.map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y)) := by
    have h1 : r.map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y)) =
        (r.map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime r))).map ψ := by
      rw [Ideal.map_map, hψ, IsLocalization.lift_comp]
    rw [h1, Localization.AtPrime.map_eq_maximalIdeal, ← hspan, Ideal.map_span, ← Set.range_comp]
    congr 1
    ext z
    simp only [Set.mem_range, Function.comp_apply, hψ, IsLocalization.lift_eq, hxalg]
  rw [Fintype.card_coe] at hdimY
  rw [← hspanY]
  refine ⟨hreg, hdimY, ?_⟩
  choose DY hDYl hDY using fun i => derivationCompletion_exists_localization_addMonoidHom
    Y.primeCompl (Localization.AtPrime Y) (D i) (hDl i)
  have hDYP : ∀ i z, DY i (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y) z) =
      algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y) (d i z) := by
    intro i z
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin m) k)
      (H),
      hDY, hD, ← IsScalarTower.algebraMap_apply]
  have hN : IsUnit (Matrix.of fun i j : B₁ => DY (i : ι ⊕ Fin m) (x j)).det := by
    have hN' : (Matrix.of fun i j : B₁ => DY (i : ι ⊕ Fin m) (x j)) =
        (algebraMap _ (Localization.AtPrime Y)).mapMatrix (Matrix.of fun i j : B₁ => D i (G j)) :=
      Matrix.ext fun i j => by
        simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hxdef, hDY]
    rw [hN', ← RingHom.map_det]
    exact IsLocalization.map_units (Localization.AtPrime Y) (⟨_, hdetH⟩ : Y.primeCompl)
  obtain ⟨δ, hδl, hδ⟩ := formalFibreCore_correct x (fun i : B₁ => (i : ι ⊕ Fin m)) DY hDYl hN
  refine ⟨fun i => δ i, fun i => hδl i, fun i j => ?_⟩
  rw [hδ, hDYP, hd]
  · by_cases hji : j = i
    · subst hji; simp
    · rw [if_neg (fun h => hji (Subtype.ext h)), if_neg hji, map_zero, map_zero]
  · intro i'
    rw [hDYP, hd, if_neg (fun h : (j : ι ⊕ Fin m) = i' => j.2 (by rw [h]; exact i'.2)), map_zero]

set_option maxHeartbeats 800000 in
open scoped Classical in

theorem formalFibreCore_isRegularLocalRing {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {ι : Type*} {b : ι → k} (hb : IsPBasis p b) (m : ℕ) (q : Ideal (MvPolynomial (Fin m) k))
    [q.IsPrime] (r : Ideal (MvPolynomial (Fin m) k)) [r.IsPrime] :
    ∃ B₁ : Finset (ι ⊕ Fin m),
      IsPBasis p (fun j : {j // j ∉ B₁} =>
        algebraMap (MvPolynomial (Fin m) k) r.ResidueField
          (Sum.elim (fun i => MvPolynomial.C (b i)) MvPolynomial.X (j : ι ⊕ Fin m))) ∧
      ∀ (Y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))
        [Y.IsPrime], Y.comap (algebraMap (MvPolynomial (Fin m) k)
          (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) = r →
        IsRegularLocalRing (Localization.AtPrime Y ⧸
          r.map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y))) ∧
        ringKrullDim (Localization.AtPrime Y ⧸
          r.map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y))) +
            (B₁.card : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime Y) ∧
        ∃ δ : {j // j ∉ B₁} → (Localization.AtPrime Y ⧸
            r.map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y)) →+
          Localization.AtPrime Y ⧸
            r.map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y))),
          (∀ i a c, δ i (a * c) = a * δ i c + c * δ i a) ∧
          ∀ i j : {j // j ∉ B₁}, δ i (Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin m) k)
            (Localization.AtPrime Y)
              (Sum.elim (fun i => MvPolynomial.C (b i)) MvPolynomial.X (j : ι ⊕ Fin m)))) =
            if j = i then 1 else 0 := by
  have hBZ := PBasis.isPBasis_mvPolynomial hb (Fin m)
  choose d hdl hd using fun i => derivationCompletion_exists_dual_addMonoidHom hBZ i
  let dD : ι ⊕ Fin m → Derivation ℤ (MvPolynomial (Fin m) k) (MvPolynomial (Fin m) k) := fun i =>
    Derivation.mk' (d i).toIntLinearMap fun a b => by simp [smul_eq_mul, hdl]
  obtain ⟨B₁, g, hpb, hgr, hspan, -, hdet⟩ := jacobianPrime_exists hb (Fin m) dD
    (fun i j => by
      change d i _ = _
      rw [hd i j]; split_ifs <;> rfl) r
  refine ⟨B₁, hpb, fun Y _ hY => ?_⟩
  choose D hDl hD using fun i => formalFibreCore_extend m q (d i) (hdl i)
  obtain ⟨-, hHreg, -⟩ := formalFibreCore_isRegularRing hb m q
  have hdD : ∀ i z, dD i z = d i z := fun i z => rfl
  exact formalFibreCore_fibre_abstract m d dD hdD _ hd D hDl hD r B₁ g hgr hspan
    (fun inst => by convert hdet) Y hY

end LargeCharacteristic

end
