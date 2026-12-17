import Foliation.AllRanks.Local.TerminalCase.FrameExpansionOfDerivation

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition SplittingOperator Local.Statement Splitting Statement Curves.LocalToGlobal StrictHenselianSetting GradedData Polynomial TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

section Homog

variable {S : StrictHenselianSetting k Ω E}

theorem boundaryMonomial_single_one (i : Fin S.dim) (hi : (i : ℕ) < S.numRoots) : boundaryMonomial S (Pi.single i 1) = S.regularParams i := by
  classical
  unfold boundaryMonomial
  rw [Finset.prod_eq_single i]
  · simp [hi]
  · intro b _ hb
    have : (Pi.single i (1 : ℤ) : Fin S.dim → ℤ) b = 0 := Pi.single_eq_of_ne hb 1
    split_ifs <;> simp [this]
  · simp

theorem param_ne_zero_of_isGradedStandard (hG : IsGradedStandard S) (i : Fin S.dim) (hi : (i : ℕ) < S.numRoots) : S.regularParams i ≠ 0 := by
  classical
  intro h0
  have := hG.kummer_indep {Pi.single i 1} (fun _ => 1) (fun _ _ => S.functionField.one_mem)
    (fun a ha b hb hab => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab)
    (by rw [Finset.sum_singleton, boundaryMonomial_single_one i hi, h0, mul_zero]) (Pi.single i 1) (Finset.mem_singleton_self _)
  exact one_ne_zero this

theorem boundaryMonomial_add (hG : IsGradedStandard S) (a b : Fin S.dim → ℤ) : boundaryMonomial S (a + b) = boundaryMonomial S a * boundaryMonomial S b := by
  unfold boundaryMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [Pi.add_apply, zpow_add₀ (param_ne_zero_of_isGradedStandard hG i hi)]
  · rw [one_mul]

theorem boundaryMonomial_zero : boundaryMonomial S 0 = 1 := by unfold boundaryMonomial; simp

structure IsAdmissibleGrading {Ξ : Type} [AddCommGroup Ξ] (S : StrictHenselianSetting k Ω E) (dg : (Fin S.dim → ℤ) →+ Ξ) : Prop where
  isStdG : IsGradedStandard S
  degree_eq_zero_iff : ∀ a, dg a = 0 ↔ boundaryMonomial S a ∈ S.functionField
  surjective : Function.Surjective dg

def IsHomogeneousOfClass {Ξ : Type} [AddCommGroup Ξ] (S : StrictHenselianSetting k Ω E) (dg : (Fin S.dim → ℤ) →+ Ξ) (χ : Ξ) (y : E) : Prop :=
  ∃ a, dg a = χ ∧ IsHomogeneousOfDegree S a y

variable {Ξ : Type} [AddCommGroup Ξ] {dg : (Fin S.dim → ℤ) →+ Ξ}

theorem isHomog_congr (hg : IsAdmissibleGrading S dg) {a b : Fin S.dim → ℤ} (hab : dg a = dg b) {y : E} (h : IsHomogeneousOfDegree S a y) :
    IsHomogeneousOfDegree S b y := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨c * boundaryMonomial S (a - b), S.functionField.mul_mem hc ((hg.degree_eq_zero_iff _).1 (by rw [_root_.map_sub, hab, sub_self])), ?_⟩
  rw [mul_assoc, ← boundaryMonomial_add hg.isStdG, sub_add_cancel]

theorem isHomog_add {a : Fin S.dim → ℤ} {x y : E} (hx : IsHomogeneousOfDegree S a x) (hy : IsHomogeneousOfDegree S a y) :
    IsHomogeneousOfDegree S a (x + y) := by
  obtain ⟨c, hc, rfl⟩ := hx; obtain ⟨c', hc', rfl⟩ := hy
  exact ⟨c + c', S.functionField.add_mem hc hc', by ring⟩

theorem isHomog_neg {a : Fin S.dim → ℤ} {x : E} (hx : IsHomogeneousOfDegree S a x) : IsHomogeneousOfDegree S a (-x) := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨-c, S.functionField.neg_mem hc, by ring⟩

theorem isHomog_sub {a : Fin S.dim → ℤ} {x y : E} (hx : IsHomogeneousOfDegree S a x) (hy : IsHomogeneousOfDegree S a y) :
    IsHomogeneousOfDegree S a (x - y) := by
  rw [sub_eq_add_neg]; exact isHomog_add hx (isHomog_neg hy)

theorem IsHomogeneousOfClass.zero (hg : IsAdmissibleGrading S dg) (χ : Ξ) : IsHomogeneousOfClass S dg χ 0 := by
  obtain ⟨a, ha⟩ := hg.surjective χ
  exact ⟨a, ha, 0, S.functionField.zero_mem, by simp⟩

theorem IsHomogeneousOfClass.add (hg : IsAdmissibleGrading S dg) {χ : Ξ} {x y : E} (hx : IsHomogeneousOfClass S dg χ x) (hy : IsHomogeneousOfClass S dg χ y) : IsHomogeneousOfClass S dg χ (x + y) := by
  obtain ⟨a, ha, hx⟩ := hx; obtain ⟨b, hb, hy⟩ := hy
  exact ⟨a, ha, isHomog_add hx (isHomog_congr hg (hb.trans ha.symm) hy)⟩

theorem IsHomogeneousOfClass.neg {χ : Ξ} {x : E} (hx : IsHomogeneousOfClass S dg χ x) : IsHomogeneousOfClass S dg χ (-x) := by
  obtain ⟨a, ha, hx⟩ := hx; exact ⟨a, ha, isHomog_neg hx⟩

theorem IsHomogeneousOfClass.sub (hg : IsAdmissibleGrading S dg) {χ : Ξ} {x y : E} (hx : IsHomogeneousOfClass S dg χ x) (hy : IsHomogeneousOfClass S dg χ y) : IsHomogeneousOfClass S dg χ (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hg hy.neg

theorem IsHomogeneousOfClass.mul (hg : IsAdmissibleGrading S dg) {χ ψ : Ξ} {x y : E} (hx : IsHomogeneousOfClass S dg χ x) (hy : IsHomogeneousOfClass S dg ψ y) :
    IsHomogeneousOfClass S dg (χ + ψ) (x * y) := by
  obtain ⟨a, ha, c, hc, rfl⟩ := hx; obtain ⟨b, hb, c', hc', rfl⟩ := hy
  refine ⟨a + b, by rw [_root_.map_add, ha, hb], c * c', S.functionField.mul_mem hc hc', ?_⟩
  rw [boundaryMonomial_add hg.isStdG]; ring

theorem IsHomogeneousOfClass.sum (hg : IsAdmissibleGrading S dg) {ι : Type*} (s : Finset ι) {χ : Ξ} {f : ι → E} (hf : ∀ i ∈ s, IsHomogeneousOfClass S dg χ (f i)) :
    IsHomogeneousOfClass S dg χ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero hg χ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add hg (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

theorem IsHomogeneousOfClass.of_mem_K {y : E} (hy : y ∈ S.functionField) : IsHomogeneousOfClass S dg 0 y := ⟨0, _root_.map_zero _, y, hy, by rw [boundaryMonomial_zero, mul_one]⟩

theorem IsHomogeneousOfClass.congr {χ ψ : Ξ} (h : χ = ψ) {y : E} (hy : IsHomogeneousOfClass S dg χ y) : IsHomogeneousOfClass S dg ψ y := h ▸ hy

theorem IsHomogeneousOfClass.deriv {a : Fin S.dim → ℤ} {X : Derivation k E E} (hX : IsHomogeneousDerivation S a X) {χ : Ξ} {y : E}
    (hy : IsHomogeneousOfClass S dg χ y) : IsHomogeneousOfClass S dg (dg a + χ) (X y) := by
  obtain ⟨b, hb, hy⟩ := hy
  exact ⟨a + b, by rw [_root_.map_add, hb], hX b y hy⟩

theorem isHomogeneousDerivation_lie {a b : Fin S.dim → ℤ} {X Y : Derivation k E E} (hX : IsHomogeneousDerivation S a X)
    (hY : IsHomogeneousDerivation S b Y) : IsHomogeneousDerivation S (a + b) ⁅X, Y⁆ := by
  intro c h hh
  rw [Derivation.commutator_apply]
  have h1 := hX (b + c) _ (hY c h hh)
  have h2 := hY (a + c) _ (hX c h hh)
  rw [← add_assoc] at h1
  rw [show b + (a + c) = a + b + c by abel] at h2
  exact isHomog_sub h1 h2

theorem eq_zero_of_sum_homogeneous_eq_zero [Fintype Ξ] (hg : IsAdmissibleGrading S dg) (y : Ξ → E) (hy : ∀ β, IsHomogeneousOfClass S dg β (y β))
    (hs : ∑ β, y β = 0) : ∀ β, y β = 0 := by
  classical
  choose rep hrep using hg.surjective
  have hinj : Function.Injective rep := fun β β' h => by rw [← hrep β, ← hrep β', h]
  have hy' : ∀ β, IsHomogeneousOfDegree S (rep β) (y β) := fun β => by
    obtain ⟨a, ha, h⟩ := hy β; exact isHomog_congr hg (ha.trans (hrep β).symm) h
  choose cβ hcK hcy using hy'
  let cf : (Fin S.dim → ℤ) → E := fun a => ∑ β, if rep β = a then cβ β else 0
  have hcf : ∀ β, cf (rep β) = cβ β := fun β => by
    simp only [cf]
    rw [Finset.sum_eq_single β (fun b _ hb => if_neg (fun h => hb (hinj h))) (by simp)]
    simp
  have hK : ∀ a ∈ Finset.univ.image rep, cf a ∈ S.functionField := fun a _ =>
    S.functionField.sum_mem fun β _ => by split_ifs; exacts [hcK β, S.functionField.zero_mem]
  have hsum : ∑ a ∈ Finset.univ.image rep, cf a * boundaryMonomial S a = 0 := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    simp_rw [hcf, ← hcy]; exact hs
  have hpair : ∀ a ∈ Finset.univ.image rep, ∀ b ∈ Finset.univ.image rep, a ≠ b → boundaryMonomial S (a - b) ∉ S.functionField := by
    intro a ha b hb hab hm
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨β', -, rfl⟩ := Finset.mem_image.1 hb
    have := (hg.degree_eq_zero_iff _).2 hm
    rw [_root_.map_sub, hrep, hrep, sub_eq_zero] at this
    exact hab (by rw [this])
  intro β
  have h0 := hg.isStdG.kummer_indep _ cf hK hpair hsum (rep β) (Finset.mem_image_of_mem rep (Finset.mem_univ β))
  rw [hcy β, ← hcf β, h0, zero_mul]

theorem derivation_eq_zero_of_forall_mem_K (hS : S.IsStandardRings) (D : Derivation k E E) (hD : ∀ g ∈ S.functionField, D g = 0) : D = 0 := by
  have : CharZero k := hS.charZero
  have : CharZero S.functionField := charZero_of_injective_algebraMap (algebraMap k S.functionField).injective
  ext y
  have hp : ∀ p : S.functionField[X], D (aeval y p) = aeval y (derivative p) * D y := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [_root_.map_add, hp, hq]; ring
    | monomial n c =>
      have hc0 : D (algebraMap S.functionField E c) = 0 := hD _ (by rw [IntermediateField.algebraMap_apply]; exact c.2)
      rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, hc0]
      simp only [smul_eq_mul, nsmul_eq_mul, _root_.map_mul, _root_.map_natCast, mul_zero, add_zero]
      ring
  have halg : IsAlgebraic S.functionField y := hS.isAlgebraic.isAlgebraic y
  have hint : IsIntegral S.functionField y := halg.isIntegral
  have hsep : (minpoly S.functionField y).Separable := (minpoly.irreducible hint).separable
  have h := hp (minpoly S.functionField y)
  rw [minpoly.aeval, _root_.map_zero] at h
  have hne := hsep.aeval_derivative_ne_zero (minpoly.aeval S.functionField y)
  simpa [hne] using h.symm

theorem exists_homogeneous_decomposition [Fintype Ξ] (hg : IsAdmissibleGrading S dg) {x : E} (hx : x ∈ S.kummerNormalization) :
    ∃ P : Ξ → E, (∀ χ, IsHomogeneousOfClass S dg χ (P χ)) ∧ x = ∑ χ, P χ := by
  classical
  obtain ⟨s, f, hf, rfl⟩ := hg.isStdG.kummerNormalization_homogeneousDecomposition x hx
  refine ⟨fun χ => ∑ a ∈ s with dg a = χ, f a, fun χ => IsHomogeneousOfClass.sum hg _ fun a ha => ?_, ?_⟩
  · rw [Finset.mem_filter] at ha; exact ⟨a, ha.2, (hf a ha.1).2⟩
  · exact (Finset.sum_fiberwise s dg f).symm

theorem coeff_isHomogeneousOfClass [Fintype Ξ] (hg : IsAdmissibleGrading S dg) {ρ : ℕ} (Xs : Fin ρ → Derivation k E E) (al : Fin ρ → Fin S.dim → ℤ)
    (hX : ∀ m, IsHomogeneousDerivation S (al m) (Xs m)) (hind : ∀ c : Fin ρ → E, ∑ j, c j • Xs j = 0 → ∀ j, c j = 0)
    (α : Fin S.dim → ℤ) (Z : Derivation k E E) (hZ : IsHomogeneousDerivation S α Z) (c : Fin ρ → E)
    (hc : ∀ m, c m ∈ S.kummerNormalization) (hZc : Z = ∑ m, c m • Xs m) : ∀ m, IsHomogeneousOfClass S dg (dg α - dg (al m)) (c m) := by
  classical
  have hS := hg.isStdG.toIsStandardRings
  choose P hP hPs using fun m => exists_homogeneous_decomposition hg (hc m)
  let d : Fin ρ → Ξ := fun m => dg (al m)
  let D : Ξ → Derivation k E E := fun β => ∑ m, P m (β - d m) • Xs m
  have hZD : Z = ∑ β, D β := by
    rw [hZc]
    simp only [D]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hPs m, Finset.sum_smul]
    exact (Fintype.sum_equiv (Equiv.subRight (d m)) _ _ (fun β => rfl)).symm
  have hDev : ∀ g ∈ S.functionField, ∀ β, β ≠ dg α → D β g = 0 := by
    intro g hgK
    let y : Ξ → E := fun β => D β g - if β = dg α then Z g else 0
    have hy : ∀ β, IsHomogeneousOfClass S dg β (y β) := by
      intro β
      refine IsHomogeneousOfClass.sub hg ?_ ?_
      · simp only [D, derivation_finsetSum_apply, Derivation.smul_apply, smul_eq_mul]
        refine IsHomogeneousOfClass.sum hg _ fun m _ => ?_
        have h1 := (hP m (β - d m)).mul hg ((IsHomogeneousOfClass.of_mem_K hgK).deriv (hX m) (dg := dg))
        exact h1.congr (by simp [d])
      · split_ifs with h
        · subst h; exact ((IsHomogeneousOfClass.of_mem_K hgK).deriv hZ (dg := dg)).congr (by simp)
        · exact IsHomogeneousOfClass.zero hg β
    have hs : ∑ β, y β = 0 := by
      simp only [y, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← derivation_finsetSum_apply, ← hZD, sub_self]
    intro β hβ
    have := eq_zero_of_sum_homogeneous_eq_zero hg y hy hs β
    simpa [y, hβ] using this
  have hD0 : ∀ β, β ≠ dg α → D β = 0 := fun β hβ => derivation_eq_zero_of_forall_mem_K hS _ fun g hgK => hDev g hgK β hβ
  have hP0 : ∀ m χ, χ ≠ dg α - d m → P m χ = 0 := by
    intro m χ hχ
    have hne : χ + d m ≠ dg α := fun h => hχ (by rw [← h]; abel)
    have := hind (fun m' => P m' (χ + d m - d m')) (hD0 _ hne) m
    simpa using this
  intro m
  rw [hPs m, Finset.sum_eq_single (dg α - d m) (fun χ _ hχ => hP0 m χ hχ) (by simp)]
  exact hP m _

end Homog

theorem inv_entry_eq_zero_of_graded {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n] {Ξ : Type*}
    (M : Matrix n n F) (hM : IsUnit M.det) (dr dc : n → Ξ) (h : ∀ j a, M j a ≠ 0 → dc a = dr j) :
    ∀ a j, M⁻¹ a j ≠ 0 → dr j = dc a := by
  classical
  intro a j hne
  let χ := dc a
  let P : Matrix n n F := Matrix.diagonal fun a' => if dc a' = χ then 1 else 0
  let Q : Matrix n n F := Matrix.diagonal fun j' => if dr j' = χ then 1 else 0
  have hPQ : M * P = Q * M := by
    ext j' a'
    simp only [P, Q, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h0 : M j' a' = 0
    · simp [h0]
    · rw [h j' a' h0, mul_comm]
  have h2 : P * M⁻¹ = M⁻¹ * Q := by
    have e1 : M⁻¹ * (M * P) * M⁻¹ = M⁻¹ * (Q * M) * M⁻¹ := by rw [hPQ]
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hM, Matrix.mul_one] at e1
  have h3 := congrFun (congrFun h2 a) j
  simp only [P, Q, Matrix.mul_diagonal, Matrix.diagonal_mul, χ, if_true, one_mul] at h3
  by_contra hc
  rw [if_neg hc, mul_zero] at h3
  exact hne h3

end Foliation.AllRanks.Local.TerminalCase
