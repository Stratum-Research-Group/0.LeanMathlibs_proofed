import LargeCharacteristic.Mixed.LogGerm.Mu
import LargeCharacteristic.Mixed.LogGerm.Basic
import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.Mixed.RankFormula
import LargeCharacteristic.LocalInvariant.Semicontinuity
import LargeCharacteristic.LocalInvariant.EqualRanks
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Mixed.LogGerm.Transport
import LargeCharacteristic.LocalInvariant.LengthBounds
import LargeCharacteristic.Mixed.LogGerm.MuDecompositionLocal

noncomputable section

universe u

open scoped Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Symbols

variable {R : Type u} [CommRing R]

def muDecompLength (W : Ideal R) [W.IsPrime] (N : Type u) [AddCommGroup N] [Module R N] : ℤ :=
  ((Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N)).toNat : ℤ)

def muDecompMult (l : List R) (W : Ideal R) [W.IsPrime] : ℤ :=
  logSymbol (fun N _ _ => muDecompLength W N) l R

def muDecompList {s : ℕ} (e : Fin s → R) (J : Finset (Fin s)) (j₀ : Fin s) : List R :=
  e j₀ :: ((J.erase j₀).sort (· ≤ ·)).map e

end Symbols

section Additivity

section GenericRankFinsum

variable {V D' : Type u} [CommRing V] [IsDomain V] [IsNoetherianRing V] [CommRing D']
  [Algebra V D'] [Module.Finite V D']

private theorem muDecompNmud_eq_of_le {W P : Ideal D'} [P.IsPrime]
    (hW : W.comap (algebraMap V D') = ⊥) (hPW : P ≤ W) : P = W := by
  by_contra hne
  have hlt := Ideal.IsIntegral.comap_lt_comap (R := V) (lt_of_le_of_ne hPW hne)
  have hW' : Ideal.under V W = ⊥ := hW
  rw [hW'] at hlt
  exact not_lt_bot hlt

private theorem muDecompNmud_length_zero {W P : Ideal D'} [W.IsPrime] (h : ¬ P ≤ W) :
    Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl (D' ⧸ P)) = 0 := by
  obtain ⟨a, haP, haW⟩ := Set.not_subset.mp h
  have : Subsingleton (LocalizedModule W.primeCompl (D' ⧸ P)) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    induction x using LocalizedModule.induction_on with
    | h m s =>
      rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
      refine ⟨⟨a, (haW : a ∉ W)⟩, ?_⟩
      rw [smul_zero, smul_zero, Submonoid.smul_def, Algebra.smul_def (A := D' ⧸ P),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr haP, zero_mul]
  exact Module.length_eq_zero

private theorem muDecompNmud_length_one (P : Ideal D') [P.IsPrime] :
    Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (D' ⧸ P)) = 1 := by
  have : IsSimpleModule (Localization.AtPrime P) (LocalizedModule P.primeCompl (D' ⧸ P)) := by
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨⟨LocalizedModule.mk 1 1, 0, fun h => ?_⟩, fun x hx z => ?_⟩
    · rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h
      obtain ⟨u, hu⟩ := h
      rw [one_smul, one_smul, smul_zero, Submonoid.smul_def, Algebra.smul_def (A := D' ⧸ P),
        mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at hu
      exact u.2 hu
    · induction x using LocalizedModule.induction_on with
      | h m s =>
      induction z using LocalizedModule.induction_on with
      | h n t =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective n
      have haP : a ∉ P := fun h => hx (by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, LocalizedModule.zero_mk])
      refine ⟨Localization.mk (b * s) (t * ⟨a, haP⟩), ?_⟩
      rw [LinearMap.toSpanSingleton_apply, LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, Algebra.smul_def (A := D' ⧸ P),
        Ideal.Quotient.algebraMap_eq, ← map_mul]
      congr 1
      ring
  exact Module.length_eq_one _ _

private def muDecompNmud_locMap (W : Ideal D') [W.IsPrime] {N N' : Type u} [AddCommGroup N]
    [Module D' N] [AddCommGroup N'] [Module D' N'] (f : N →ₗ[D'] N') :
    LocalizedModule W.primeCompl N →ₗ[Localization.AtPrime W] LocalizedModule W.primeCompl N' :=
  (IsLocalizedModule.map W.primeCompl (LocalizedModule.mkLinearMap W.primeCompl N)
    (LocalizedModule.mkLinearMap W.primeCompl N') f).extendScalarsOfIsLocalization
    W.primeCompl (Localization.AtPrime W)

private theorem muDecompNmud_locMap_injective (W : Ideal D') [W.IsPrime] {N N' : Type u}
    [AddCommGroup N] [Module D' N] [AddCommGroup N'] [Module D' N'] (f : N →ₗ[D'] N')
    (hf : Function.Injective f) : Function.Injective (muDecompNmud_locMap W f) :=
  IsLocalizedModule.map_injective W.primeCompl _ _ f hf

private theorem muDecompNmud_locMap_surjective (W : Ideal D') [W.IsPrime] {N N' : Type u}
    [AddCommGroup N] [Module D' N] [AddCommGroup N'] [Module D' N'] (f : N →ₗ[D'] N')
    (hf : Function.Surjective f) : Function.Surjective (muDecompNmud_locMap W f) :=
  IsLocalizedModule.map_surjective W.primeCompl _ _ f hf

private theorem muDecompNmud_locMap_exact (W : Ideal D') [W.IsPrime] {N₁ N₂ N₃ : Type u}
    [AddCommGroup N₁] [Module D' N₁] [AddCommGroup N₂] [Module D' N₂] [AddCommGroup N₃]
    [Module D' N₃] (f : N₁ →ₗ[D'] N₂) (g : N₂ →ₗ[D'] N₃) (hfg : Function.Exact f g) :
    Function.Exact (muDecompNmud_locMap W f) (muDecompNmud_locMap W g) :=
  IsLocalizedModule.map_exact W.primeCompl _ _ _ f g hfg

private theorem muDecompNmud_length_equiv (W : Ideal D') [W.IsPrime] {N N' : Type u}
    [AddCommGroup N] [Module D' N] [AddCommGroup N'] [Module D' N'] (e : N ≃ₗ[D'] N') :
    Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N) =
      Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N') :=
  le_antisymm
    (Module.length_le_of_injective _ (muDecompNmud_locMap_injective W e.toLinearMap e.injective))
    (Module.length_le_of_injective _
      (muDecompNmud_locMap_injective W e.symm.toLinearMap e.symm.injective))

private theorem muDecompNmud_length_subsingleton (W : Ideal D') [W.IsPrime] (N : Type u)
    [AddCommGroup N] [Module D' N] [Subsingleton N] :
    Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N) = 0 := by
  have : Subsingleton (LocalizedModule W.primeCompl N) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    induction x using LocalizedModule.induction_on with
    | h m s => rw [Subsingleton.elim m 0, LocalizedModule.zero_mk]
  exact Module.length_eq_zero

private def muDecompNmud_len (W : Ideal D') (N : Type u) [AddCommGroup N] [Module D' N] : ℤ :=
  if h : W.IsPrime then (haveI := h; muDecompLength W N) else 0

private theorem muDecompNmud_minimal {W : Ideal D'} (hW : W.IsPrime ∧ W.comap (algebraMap V D') = ⊥) :
    W ∈ minimalPrimes D' :=
  ⟨⟨hW.1, bot_le⟩, fun Q hQ hQW => by
    have := hQ.1
    exact (muDecompNmud_eq_of_le hW.2 hQW).ge⟩

private theorem muDecompNmud_finite :
    {W : Ideal D' | W.IsPrime ∧ W.comap (algebraMap V D') = ⊥}.Finite := by
  have : IsNoetherianRing D' := isNoetherian_of_tower V inferInstance
  exact (minimalPrimes.finite_of_isNoetherianRing D').subset fun W hW => muDecompNmud_minimal hW

private theorem muDecompNmud_len_eq (W : Ideal D') [hW : W.IsPrime] (N : Type u) [AddCommGroup N]
    [Module D' N] : muDecompNmud_len W N =
      ((Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N)).toNat : ℤ) := by
  simp only [muDecompNmud_len, dif_pos hW]
  rfl

private theorem muDecompNmud_main {N : Type u} [AddCommGroup N] [Module D' N]
    (hN : Module.Finite D' N) :
    (∀ (W : Ideal D') [W.IsPrime], W.comap (algebraMap V D') = ⊥ →
      Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N) ≠ ⊤) ∧
    ∀ [Module V N] [IsScalarTower V D' N],
      ((genericRank V N : ℕ) : ℤ) = ∑ W ∈ (muDecompNmud_finite (V := V) (D' := D')).toFinset,
        muDecompNmud_len W N * (genericRank V (D' ⧸ W) : ℤ) := by
  set T := (muDecompNmud_finite (V := V) (D' := D')).toFinset with hT
  have memT : ∀ W, W ∈ T ↔ W.IsPrime ∧ W.comap (algebraMap V D') = ⊥ := fun W => by
    rw [hT, Set.Finite.mem_toFinset]
    rfl
  have : IsNoetherianRing D' := isNoetherian_of_tower V inferInstance
  induction hN using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime D' with
  | subsingleton N =>
    refine ⟨?_, ?_⟩
    · intro W _ _
      rw [muDecompNmud_length_subsingleton]
      simp
    · intro _ _
      rw [finiteAlgebraRank_genericRank_eq_finrank, Module.finrank_zero_of_subsingleton]
      refine (Finset.sum_eq_zero fun W hW => ?_).symm
      have := ((memT W).1 hW).1
      rw [muDecompNmud_len_eq, muDecompNmud_length_subsingleton]
      simp
  | quotient N p e =>
    have key : ∀ (W : Ideal D') [W.IsPrime], W.comap (algebraMap V D') = ⊥ →
        Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N) =
          if p.asIdeal = W then 1 else 0 := by
      intro W _ hW
      rw [muDecompNmud_length_equiv W e]
      split_ifs with h
      · subst h
        exact muDecompNmud_length_one _
      · exact muDecompNmud_length_zero fun hle => h (muDecompNmud_eq_of_le hW hle)
    refine ⟨?_, ?_⟩
    · intro W _ hW
      rw [key W hW]
      split_ifs <;> simp
    · intro _ _
      have hrk : genericRank V N = genericRank V (D' ⧸ p.asIdeal) := by
        rw [finiteAlgebraRank_genericRank_eq_finrank, finiteAlgebraRank_genericRank_eq_finrank]
        exact (e.restrictScalars V).finrank_eq
      rw [hrk]
      have hterm : ∀ W ∈ T, muDecompNmud_len W N * (genericRank V (D' ⧸ W) : ℤ) =
          if p.asIdeal = W then (genericRank V (D' ⧸ p.asIdeal) : ℤ) else 0 := by
        intro W hW
        obtain ⟨hWp, hW0⟩ := (memT W).1 hW
        rw [muDecompNmud_len_eq, key W hW0]
        split_ifs with h
        · subst h
          simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      split_ifs with hpT
      · rfl
      · have hne : p.asIdeal.comap (algebraMap V D') ≠ ⊥ := fun h =>
          hpT ((memT _).2 ⟨p.isPrime, h⟩)
        obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have : Module.Finite V (D' ⧸ p.asIdeal) :=
          Module.Finite.of_surjective (Ideal.Quotient.mkₐ V p.asIdeal).toLinearMap
            (Ideal.Quotient.mkₐ_surjective V _)
        have h0 : genericRank V (D' ⧸ p.asIdeal) = 0 := by
          rw [genericRank_eq_zero_iff]
          refine ⟨r, hr0, fun x => ?_⟩
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply V D' (D' ⧸ p.asIdeal),
            Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_comap.mp hr)
        simp [h0]
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    have hlen : ∀ (W : Ideal D') [W.IsPrime],
        Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N₂) =
          Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N₁) +
            Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N₃) := by
      intro W _
      exact Module.length_eq_add_of_exact _ _ (muDecompNmud_locMap_injective W f hf)
        (muDecompNmud_locMap_surjective W g hg) (muDecompNmud_locMap_exact W f g hfg)
    refine ⟨?_, ?_⟩
    · intro W _ hW
      rw [hlen W]
      exact WithTop.add_ne_top.2 ⟨h₁.1 W hW, h₃.1 W hW⟩
    · intro _ _
      letI : Module V N₁ := Module.compHom N₁ (algebraMap V D')
      letI : Module V N₃ := Module.compHom N₃ (algebraMap V D')
      have : IsScalarTower V D' N₁ := ⟨fun r d n => by rw [Algebra.smul_def, mul_smul]; rfl⟩
      have : IsScalarTower V D' N₃ := ⟨fun r d n => by rw [Algebra.smul_def, mul_smul]; rfl⟩
      have : Module.Finite V N₂ := Module.Finite.trans D' N₂
      have hrk := genericRank_eq_add_of_exact (R := V) (f.restrictScalars V) (g.restrictScalars V)
        hf hg (Submodule.ext fun x => by
          rw [LinearMap.mem_range, LinearMap.mem_ker]
          exact (hfg x).symm)
      rw [hrk, Nat.cast_add, h₁.2, h₃.2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun W hW => ?_
      obtain ⟨hWp, hW0⟩ := (memT W).1 hW
      rw [muDecompNmud_len_eq, muDecompNmud_len_eq, muDecompNmud_len_eq, hlen W, ← add_mul,
        ENat.toNat_add (h₁.1 W hW0) (h₃.1 W hW0), Nat.cast_add]

end GenericRankFinsum

theorem muDecomp_genericRank_eq_finsum {V D' M : Type u} [CommRing V] [IsDomain V]
    [IsNoetherianRing V] [CommRing D'] [Algebra V D'] [Module.Finite V D'] [AddCommGroup M]
    [Module D' M] [Module V M] [IsScalarTower V D' M] [Module.Finite D' M] :
    (genericRank V M : ℤ) =
      ∑ᶠ (W : Ideal D') (hW : W.IsPrime ∧ W.comap (algebraMap V D') = ⊥),
        (haveI := hW.1; muDecompLength W M) * (genericRank V (D' ⧸ W) : ℤ) := by
  rw [(muDecompNmud_main (V := V) (inferInstance : Module.Finite D' M)).2,
    ← finsum_mem_eq_finite_toFinset_sum _ muDecompNmud_finite]
  refine finsum_congr fun W => finsum_congr fun hW => ?_
  have : W.IsPrime := hW.1
  rw [muDecompNmud_len_eq]
  rfl

section SymNmud

private theorem muDecompNmud_symbol_congr {R : Type u} [CommRing R]
    (ρ : (M : Type u) → [AddCommGroup M] → [Module R M] → ℤ)
    (hρ : ∀ (N N' : Type u) [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'],
      (N ≃ₗ[R] N') → ρ N = ρ N') :
    ∀ (l : List R) (N N' : Type u) [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'],
      (N ≃ₗ[R] N') → logSymbol ρ l N = logSymbol ρ l N'
  | [], N, N', _, _, _, _, f => by
      simp only [logSymbol]
      exact hρ N N' f
  | r :: l, N, N', _, _, _, _, f => by
      simp only [logSymbol]
      congr 1
      · apply muDecompNmud_symbol_congr ρ hρ l
        refine Submodule.Quotient.equiv _ _ f ?_
        rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
      · apply muDecompNmud_symbol_congr ρ hρ l
        refine f.ofSubmodules _ _ ?_
        ext x
        rw [Submodule.mem_map_equiv, Submodule.mem_torsionBy_iff, Submodule.mem_torsionBy_iff,
          ← map_smul, LinearEquiv.map_eq_zero_iff]

private theorem muDecompNmud_symbol_subsingleton {R : Type u} [CommRing R]
    (ρ : (M : Type u) → [AddCommGroup M] → [Module R M] → ℤ)
    (hρ : ∀ (N : Type u) [AddCommGroup N] [Module R N], Subsingleton N → ρ N = 0) :
    ∀ (l : List R) (N : Type u) [AddCommGroup N] [Module R N], Subsingleton N →
      logSymbol ρ l N = 0
  | [], N, _, _, h => by
      simp only [logSymbol]
      exact hρ N h
  | r :: l, N, _, _, h => by
      simp only [logSymbol]
      rw [muDecompNmud_symbol_subsingleton ρ hρ l _ (Submodule.Quotient.mk_surjective _).subsingleton,
        muDecompNmud_symbol_subsingleton ρ hρ l _ (Subtype.val_injective.subsingleton), sub_zero]

private theorem muDecompNmud_symbol_sum {R : Type u} [CommRing R] {ι : Type*} (s : Finset ι)
    (c : ι → ℤ) (ρ : ι → (M : Type u) → [AddCommGroup M] → [Module R M] → ℤ) :
    ∀ (l : List R) (N : Type u) [AddCommGroup N] [Module R N],
      logSymbol (fun N _ _ => ∑ i ∈ s, c i * ρ i N) l N = ∑ i ∈ s, c i * logSymbol (ρ i) l N
  | [], N, _, _ => by simp only [logSymbol]
  | r :: l, N, _, _ => by
      simp only [logSymbol]
      rw [muDecompNmud_symbol_sum s c ρ l, muDecompNmud_symbol_sum s c ρ l,
        ← Finset.sum_sub_distrib]
      simp only [mul_sub]

private theorem muDecompNmud_symbol_restrict {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] (ρ : (M : Type u) → [AddCommGroup M] → [Module R M] → ℤ)
    (hρ : ∀ (N N' : Type u) [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'],
      (N ≃ₗ[R] N') → ρ N = ρ N') :
    ∀ (l : List R) (M : Type u) [AddCommGroup M] [Module R' M] [Module R M]
      [IsScalarTower R R' M],
      logSymbol (fun N _ _ => letI := Module.compHom N (algebraMap R R'); ρ N)
        (l.map (algebraMap R R')) M = logSymbol ρ l M
  | [], M, _, _, _, _ => by
      simp only [List.map_nil, logSymbol]
      have h : Module.compHom M (algebraMap R R') = ‹Module R M› :=
        Module.ext (funext fun r => funext fun m => algebraMap_smul R' r m)
      exact congrArg (fun i : Module R M => @ρ M _ i) h
  | r :: l, M, _, _, _, _ => by
      simp only [List.map_cons, logSymbol]
      congr 1
      · rw [muDecompNmud_symbol_restrict ρ hρ l]
        apply muDecompNmud_symbol_congr ρ hρ l
        refine (Submodule.Quotient.restrictScalarsEquiv R _).symm.trans
          (Submodule.quotEquivOfEq _ _ ?_)
        ext m
        rw [Submodule.restrictScalars_mem, logBasicMu_mem_span_smul_top_iff,
          logBasicMu_mem_span_smul_top_iff]
        simp only [algebraMap_smul]
      · rw [muDecompNmud_symbol_restrict ρ hρ l]
        apply muDecompNmud_symbol_congr ρ hρ l
        exact
          { toFun := fun x => ⟨x.1, by
              rw [Submodule.mem_torsionBy_iff, ← algebraMap_smul R' r]
              exact (Submodule.mem_torsionBy_iff _ _).mp x.2⟩
            invFun := fun x => ⟨x.1, by
              rw [Submodule.mem_torsionBy_iff, algebraMap_smul R' r]
              exact (Submodule.mem_torsionBy_iff _ _).mp x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }

end SymNmud

section GenNmud

variable {R A : Type u} [CommRing R] [CommRing A] [IsDomain A] {I : Ideal R}

private def muDecompNmud_rW (φ : A →+* R ⧸ I) (W : Ideal R) : ℤ :=
  if h : I ≤ W then
    (letI := ((Ideal.Quotient.factor h).comp φ).toModule; (genericRank A (R ⧸ W) : ℤ))
  else 0

private theorem muDecompNmud_gen_eq_of_le (φ : A →+* R ⧸ I) (hφ : φ.Finite) {W P : Ideal R}
    [P.IsPrime] (hIP : I ≤ P) (hW : (W.map (Ideal.Quotient.mk I)).comap φ = ⊥) (hPW : P ≤ W) :
    P = W := by
  letI : Algebra A (R ⧸ I) := φ.toAlgebra
  have : Module.Finite A (R ⧸ I) := hφ
  by_contra hne
  have hPm : (P.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hlt : P.map (Ideal.Quotient.mk I) < W.map (Ideal.Quotient.mk I) := by
    refine lt_of_le_of_ne (Ideal.map_mono hPW) fun h => hne ?_
    have := congrArg (Ideal.comap (Ideal.Quotient.mk I)) h
    rwa [Ideal.comap_map_mk hIP, Ideal.comap_map_mk (hIP.trans hPW)] at this
  have hlt' := Ideal.IsIntegral.comap_lt_comap (R := A) hlt
  have hW' : Ideal.under A (W.map (Ideal.Quotient.mk I)) = ⊥ := hW
  rw [hW'] at hlt'
  exact not_lt_bot hlt'

private theorem muDecompNmud_gen_finite [IsNoetherianRing R] (φ : A →+* R ⧸ I) (hφ : φ.Finite) :
    {W : Ideal R | W.IsPrime ∧ I ≤ W ∧ (W.map (Ideal.Quotient.mk I)).comap φ = ⊥}.Finite := by
  refine ((minimalPrimes.finite_of_isNoetherianRing (R ⧸ I)).image
    (Ideal.comap (Ideal.Quotient.mk I))).subset ?_
  rintro W ⟨hWp, hIW, hW0⟩
  refine ⟨W.map (Ideal.Quotient.mk I), ⟨⟨?_, bot_le⟩, fun Q hQ hQW => ?_⟩, Ideal.comap_map_mk hIW⟩
  · exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  · have hQp : Q.IsPrime := hQ.1
    have hIQ : I ≤ Q.comap (Ideal.Quotient.mk I) := fun x hx => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Q.zero_mem
    have hle : Q.comap (Ideal.Quotient.mk I) ≤ W := by
      rw [← Ideal.comap_map_mk hIW]
      exact Ideal.comap_mono hQW
    have := muDecompNmud_gen_eq_of_le φ hφ hIQ hW0 hle
    rw [← this, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

private theorem muDecompNmud_gen_finiteA (φ : A →+* R ⧸ I) (hφ : φ.Finite) (N : Type u)
    [AddCommGroup N] [Module R N] [Module A N] [Module.Finite R N]
    (hI : ∀ x : N, ∀ i ∈ I, i • x = 0)
    (hC : ∀ (a : A) (r : R), Ideal.Quotient.mk I r = φ a → ∀ x : N, a • x = r • x) :
    Module.Finite A N := by
  letI : Algebra A (R ⧸ I) := φ.toAlgebra
  have : Module.Finite A (R ⧸ I) := hφ
  have hT : Module.IsTorsionBySet R N I := fun x i => hI x i.1 i.2
  letI : Module (R ⧸ I) N := hT.module
  have : IsScalarTower A (R ⧸ I) N := ⟨fun a b x => by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (φ a)
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Algebra.smul_def, show algebraMap A (R ⧸ I) a = φ a from rfl, ← hr, ← map_mul,
      hT.mk_smul, hT.mk_smul, hC a r hr, mul_smul]⟩
  have : Module.Finite (R ⧸ I) N := Module.Finite.of_restrictScalars_finite R (R ⧸ I) N
  exact Module.Finite.trans (R ⧸ I) N

end GenNmud

section GenNmud2

variable {R A : Type u} [CommRing R] [CommRing A] [IsDomain A] {I : Ideal R}

private theorem muDecompNmud_gen_main [IsNoetherianRing R] (φ : A →+* R ⧸ I) (hφ : φ.Finite)
    {N : Type u} [AddCommGroup N] [Module R N] (hN : Module.Finite R N) :
    (∀ x : N, ∀ i ∈ I, i • x = 0) →
    (∀ (W : Ideal R) [W.IsPrime], I ≤ W → (W.map (Ideal.Quotient.mk I)).comap φ = ⊥ →
      Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N) ≠ ⊤) ∧
    ∀ [Module A N], (∀ (a : A) (r : R), Ideal.Quotient.mk I r = φ a → ∀ x : N, a • x = r • x) →
      ((genericRank A N : ℕ) : ℤ) = ∑ W ∈ (muDecompNmud_gen_finite φ hφ).toFinset,
        muDecompNmud_len W N * muDecompNmud_rW φ W := by
  set T := (muDecompNmud_gen_finite φ hφ).toFinset with hT
  have memT : ∀ W, W ∈ T ↔
      W.IsPrime ∧ I ≤ W ∧ (W.map (Ideal.Quotient.mk I)).comap φ = ⊥ := fun W => by
    rw [hT, Set.Finite.mem_toFinset]
    rfl
  induction hN using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N =>
    intro _
    refine ⟨?_, ?_⟩
    · intro W _ _ _
      rw [muDecompNmud_length_subsingleton]
      simp
    · intro _ _
      rw [finiteAlgebraRank_genericRank_eq_finrank, Module.finrank_zero_of_subsingleton]
      refine (Finset.sum_eq_zero fun W hW => ?_).symm
      have := ((memT W).1 hW).1
      rw [muDecompNmud_len_eq, muDecompNmud_length_subsingleton]
      simp
  | quotient N p e =>
    intro hI
    have hIp : I ≤ p.asIdeal := fun i hi => by
      have h := congrArg e (hI (e.symm 1) i hi)
      rw [map_smul, e.apply_symm_apply, map_zero, Algebra.smul_def, mul_one,
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at h
      exact h
    have key : ∀ (W : Ideal R) [W.IsPrime], I ≤ W → (W.map (Ideal.Quotient.mk I)).comap φ = ⊥ →
        Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N) =
          if p.asIdeal = W then 1 else 0 := by
      intro W _ _ hW
      rw [muDecompNmud_length_equiv W e]
      split_ifs with h
      · subst h
        exact muDecompNmud_length_one _
      · exact muDecompNmud_length_zero fun hle => h (muDecompNmud_gen_eq_of_le φ hφ hIp hW hle)
    refine ⟨?_, ?_⟩
    · intro W _ hIW hW
      rw [key W hIW hW]
      split_ifs <;> simp
    · intro _ hC
      letI iP : Module A (R ⧸ p.asIdeal) := ((Ideal.Quotient.factor hIp).comp φ).toModule
      have hCP : ∀ (a : A) (r : R), Ideal.Quotient.mk I r = φ a →
          ∀ y : R ⧸ p.asIdeal, a • y = r • y := by
        intro a r hr y
        show (Ideal.Quotient.factor hIp) (φ a) * y = r • y
        rw [← hr, Ideal.Quotient.factor_mk, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
      let eA : N ≃ₗ[A] R ⧸ p.asIdeal :=
        { e.toAddEquiv with
          map_smul' := fun a x => by
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (φ a)
            simp only [RingHom.id_apply]
            rw [hC a r hr, hCP a r hr]
            exact e.map_smul r x }
      have hrk : genericRank A N = genericRank A (R ⧸ p.asIdeal) := by
        rw [finiteAlgebraRank_genericRank_eq_finrank, finiteAlgebraRank_genericRank_eq_finrank]
        exact eA.finrank_eq
      have hrW : muDecompNmud_rW φ p.asIdeal = (genericRank A (R ⧸ p.asIdeal) : ℤ) := by
        simp only [muDecompNmud_rW, dif_pos hIp]
      rw [hrk]
      have hterm : ∀ W ∈ T, muDecompNmud_len W N * muDecompNmud_rW φ W =
          if p.asIdeal = W then (genericRank A (R ⧸ p.asIdeal) : ℤ) else 0 := by
        intro W hW
        obtain ⟨hWp, hIW, hW0⟩ := (memT W).1 hW
        rw [muDecompNmud_len_eq, key W hIW hW0]
        split_ifs with h
        · subst h
          simp [hrW]
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      split_ifs with hpT
      · rfl
      · have hne : (p.asIdeal.map (Ideal.Quotient.mk I)).comap φ ≠ ⊥ := fun h =>
          hpT ((memT _).2 ⟨p.isPrime, hIp, h⟩)
        obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have : Module.Finite A (R ⧸ p.asIdeal) :=
          muDecompNmud_gen_finiteA φ hφ (R ⧸ p.asIdeal) (fun y i hi => by
            rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
              Ideal.Quotient.eq_zero_iff_mem.mpr (hIp hi), zero_mul]) hCP
        have h0 : genericRank A (R ⧸ p.asIdeal) = 0 := by
          rw [genericRank_eq_zero_iff]
          refine ⟨a, ha0, fun y => ?_⟩
          obtain ⟨r, hr, hra⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp
            (Ideal.mem_comap.mp ha)
          rw [hCP a r hra, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
            Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
        simp [h0]
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    intro hI
    have hI₁ : ∀ x : N₁, ∀ i ∈ I, i • x = 0 := fun x i hi => hf (by
      rw [map_smul, map_zero]
      exact hI _ i hi)
    have hI₃ : ∀ x : N₃, ∀ i ∈ I, i • x = 0 := fun x i hi => by
      obtain ⟨y, rfl⟩ := hg x
      rw [← map_smul, hI y i hi, map_zero]
    have h₁' := h₁ hI₁
    have h₃' := h₃ hI₃
    have hlen : ∀ (W : Ideal R) [W.IsPrime],
        Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N₂) =
          Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N₁) +
            Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl N₃) := by
      intro W _
      exact Module.length_eq_add_of_exact _ _ (muDecompNmud_locMap_injective W f hf)
        (muDecompNmud_locMap_surjective W g hg) (muDecompNmud_locMap_exact W f g hfg)
    refine ⟨?_, ?_⟩
    · intro W _ hIW hW
      rw [hlen W]
      exact WithTop.add_ne_top.2 ⟨h₁'.1 W hIW hW, h₃'.1 W hIW hW⟩
    · intro _ hC
      have hT₁ : Module.IsTorsionBySet R N₁ I := fun x i => hI₁ x i.1 i.2
      have hT₃ : Module.IsTorsionBySet R N₃ I := fun x i => hI₃ x i.1 i.2
      letI : Module (R ⧸ I) N₁ := hT₁.module
      letI : Module (R ⧸ I) N₃ := hT₃.module
      letI : Module A N₁ := Module.compHom N₁ φ
      letI : Module A N₃ := Module.compHom N₃ φ
      have hC₁ : ∀ (a : A) (r : R), Ideal.Quotient.mk I r = φ a → ∀ x : N₁, a • x = r • x := by
        intro a r hr x
        show φ a • x = r • x
        rw [← hr, hT₁.mk_smul]
      have hC₃ : ∀ (a : A) (r : R), Ideal.Quotient.mk I r = φ a → ∀ x : N₃, a • x = r • x := by
        intro a r hr x
        show φ a • x = r • x
        rw [← hr, hT₃.mk_smul]
      have : Module.Finite A N₂ := muDecompNmud_gen_finiteA φ hφ N₂ hI hC
      let fA : N₁ →ₗ[A] N₂ :=
        { f.toAddMonoidHom with
          map_smul' := fun a x => by
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (φ a)
            simp only [AddMonoidHom.toFun_eq_coe, LinearMap.toAddMonoidHom_coe, RingHom.id_apply]
            rw [hC₁ a r hr, hC a r hr, map_smul] }
      let gA : N₂ →ₗ[A] N₃ :=
        { g.toAddMonoidHom with
          map_smul' := fun a x => by
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (φ a)
            simp only [AddMonoidHom.toFun_eq_coe, LinearMap.toAddMonoidHom_coe, RingHom.id_apply]
            rw [hC a r hr, hC₃ a r hr, map_smul] }
      have hrk := genericRank_eq_add_of_exact (R := A) fA gA hf hg (Submodule.ext fun x => by
        rw [LinearMap.mem_range, LinearMap.mem_ker]
        exact (hfg x).symm)
      rw [hrk, Nat.cast_add, h₁'.2 hC₁, h₃'.2 hC₃, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun W hW => ?_
      obtain ⟨hWp, hIW, hW0⟩ := (memT W).1 hW
      rw [muDecompNmud_len_eq, muDecompNmud_len_eq, muDecompNmud_len_eq, hlen W, ← add_mul,
        ENat.toNat_add (h₁'.1 W hIW hW0) (h₃'.1 W hIW hW0), Nat.cast_add]

end GenNmud2

section RankEqNmud

variable {D : Type u} [CommRing D] {s : ℕ} {e : Fin s → D} {j : Fin s} {κ : Type u} [Field κ]
  {n : ℕ}

private theorem muDecompNmud_rank_top
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+* D ⧸ Ideal.span {e j}) :
    (letI := ψ.toModule;
      genericRank (MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ) (D ⧸ Ideal.span {e j})) =
      logBasicMuR ψ (Finset.notMem_erase j Finset.univ) (D ⧸ Ideal.span {e j}) := by
  set ε := logBasicMuEmb (n := n) (Finset.notMem_erase j Finset.univ) with hε
  have hrange : ∀ x, x ∈ Set.range ε := by
    rintro (i | ⟨k, hk⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩, rfl⟩
  have hbij : Function.Bijective (MvPowerSeries.rename (R := κ) ε) := by
    refine ⟨MvPowerSeries.rename_injective ε, fun p => ⟨MvPowerSeries.killCompl ε p, ?_⟩⟩
    have hm := logBasicMu_sub_rename_killCompl_mem (κ := κ) ε p
    have hempty : (Set.range ε)ᶜ = ∅ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact hrange x
    rw [hempty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot, sub_eq_zero] at hm
    exact hm.symm
  unfold logBasicMuR
  letI := ψ.toModule
  have : IsDomain (MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ) :=
    NoZeroDivisors.to_isDomain _
  letI := Module.compHom (D ⧸ Ideal.span {e j}) (logBasicMuRestr ψ
    (Finset.notMem_erase j Finset.univ))
  have : IsDomain (MvPowerSeries (Fin n ⊕ {k // k ∈ Finset.univ.erase j}) κ) :=
    NoZeroDivisors.to_isDomain _
  exact (logBasicMu_genericRank_congr (MvPowerSeries.rename (R := κ) ε).toRingHom hbij
    (AddEquiv.refl _) fun a m => rfl).symm

private theorem muDecompNmud_peel_list [IsNoetherianRing D]
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+* D ⧸ Ideal.span {e j})
    (hψfin : ψ.Finite)
    (hψX : ∀ k : {k : Fin s // k ≠ j}, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k))
    (ρ : (M : Type u) → [AddCommGroup M] → [Module (D ⧸ Ideal.span {e j}) M] → ℤ)
    (U : Finset (Fin s)) (hjU : j ∉ U)
    (hρ : ∀ (N : Type u) [AddCommGroup N] [Module (D ⧸ Ideal.span {e j}) N]
      [Module.Finite (D ⧸ Ideal.span {e j}) N],
      (∀ x, x ∉ U → ∀ m : N, Ideal.Quotient.mk (Ideal.span {e j}) (e x) • m = 0) →
        ρ N = logBasicMuR ψ hjU N) :
    ∀ (l : List (Fin s)) (T : Finset (Fin s)) (hjT : j ∉ T), l.Nodup → (∀ k ∈ l, k ∈ T) →
      U = T \ l.toFinset →
      ∀ (M : Type u) [AddCommGroup M] [Module (D ⧸ Ideal.span {e j}) M]
        [Module.Finite (D ⧸ Ideal.span {e j}) M],
        (∀ x, x ∉ T → ∀ m : M, Ideal.Quotient.mk (Ideal.span {e j}) (e x) • m = 0) →
        (logBasicMuR ψ hjT M : ℤ) =
          logSymbol ρ (l.map fun k => Ideal.Quotient.mk (Ideal.span {e j}) (e k)) M
  | [], T, hjT, _, _, hU, M, _, _, _, hkill => by
      simp only [List.map_nil, logSymbol]
      have hUT : U = T := by simpa using hU
      subst hUT
      exact (hρ M hkill).symm
  | k :: l, T, hjT, hnd, hlT, hU, M, _, _, _, hkill => by
      have hkT : k ∈ T := hlT k (List.mem_cons_self ..)
      have hkl : k ∉ l := (List.nodup_cons.mp hnd).1
      have hjT' : j ∉ T.erase k := fun h => hjT (Finset.mem_of_mem_erase h)
      have hlT' : ∀ k' ∈ l, k' ∈ T.erase k := fun k' hk' =>
        Finset.mem_erase.mpr ⟨fun h => hkl (h ▸ hk'), hlT k' (List.mem_cons_of_mem _ hk')⟩
      have hU' : U = T.erase k \ l.toFinset := by
        rw [hU]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset, List.mem_cons]
        tauto
      simp only [List.map_cons, logSymbol]
      have hP := logBasicMu_peel ψ hψX hjT hkT M (logBasicMu_finite ψ hψfin hψX hjT M hkill)
      have hQ := muDecompNmud_peel_list ψ hψfin hψX ρ U hjU hρ l (T.erase k) hjT'
        (List.nodup_cons.mp hnd).2 hlT' hU'
        (M ⧸ (Ideal.span {Ideal.Quotient.mk (Ideal.span {e j}) (e k)} • ⊤ :
          Submodule (D ⧸ Ideal.span {e j}) M)) (by
          intro x hx q
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          by_cases hxk : x = k
          · subst hxk
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
            exact (logBasicMu_mem_span_smul_top_iff _ _).mpr ⟨m, rfl⟩
          · have hxT : x ∉ T := fun h => hx (Finset.mem_erase.mpr ⟨hxk, h⟩)
            rw [← Submodule.Quotient.mk_smul, hkill x hxT m, Submodule.Quotient.mk_zero])
      have hT := muDecompNmud_peel_list ψ hψfin hψX ρ U hjU hρ l (T.erase k) hjT'
        (List.nodup_cons.mp hnd).2 hlT' hU'
        (Submodule.torsionBy (D ⧸ Ideal.span {e j}) M (Ideal.Quotient.mk (Ideal.span {e j}) (e k))) (by
          intro x hx m
          by_cases hxk : x = k
          · subst hxk
            exact Subtype.ext ((Submodule.mem_torsionBy_iff _ _).mp m.2)
          · have hxT : x ∉ T := fun h => hx (Finset.mem_erase.mpr ⟨hxk, h⟩)
            exact Subtype.ext (hkill x hxT m.1))
      rw [← hQ, ← hT]
      omega

end RankEqNmud

section RankEqNmud2

private def muDecompNmud_lenVia {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    (W : Ideal R) (N : Type u) [AddCommGroup N] [Module R' N] : ℤ :=
  letI := Module.compHom N (algebraMap R R')
  muDecompNmud_len W N

private theorem muDecompNmud_len_equiv {R : Type u} [CommRing R] (W : Ideal R) (N N' : Type u)
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] (f : N ≃ₗ[R] N') :
    muDecompNmud_len W N = muDecompNmud_len W N' := by
  by_cases h : W.IsPrime
  · rw [muDecompNmud_len_eq, muDecompNmud_len_eq, muDecompNmud_length_equiv W f]
  · simp [muDecompNmud_len, h]

private theorem muDecompNmud_len_subsingleton {R : Type u} [CommRing R] (W : Ideal R)
    (N : Type u) [AddCommGroup N] [Module R N] (hN : Subsingleton N) :
    muDecompNmud_len W N = 0 := by
  by_cases h : W.IsPrime
  · rw [muDecompNmud_len_eq, muDecompNmud_length_subsingleton]
    simp
  · simp [muDecompNmud_len, h]

private theorem muDecompNmud_gen_rW_zero {R A : Type u} [CommRing R] [CommRing A] [IsDomain A]
    {I : Ideal R} (φ : A →+* R ⧸ I) (hφ : φ.Finite) {P : Ideal R} [P.IsPrime]
    (hIP : I ≤ P) (hne : (P.map (Ideal.Quotient.mk I)).comap φ ≠ ⊥) :
    muDecompNmud_rW φ P = 0 := by
  simp only [muDecompNmud_rW, dif_pos hIP]
  letI iP : Module A (R ⧸ P) := ((Ideal.Quotient.factor hIP).comp φ).toModule
  have hCP : ∀ (a : A) (r : R), Ideal.Quotient.mk I r = φ a → ∀ y : R ⧸ P, a • y = r • y := by
    intro a r hr y
    show (Ideal.Quotient.factor hIP) (φ a) * y = r • y
    rw [← hr, Ideal.Quotient.factor_mk, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have : Module.Finite A (R ⧸ P) :=
    muDecompNmud_gen_finiteA φ hφ (R ⧸ P) (fun y i hi => by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr (hIP hi), zero_mul]) hCP
  have h0 : genericRank A (R ⧸ P) = 0 := by
    rw [genericRank_eq_zero_iff]
    refine ⟨a, ha0, fun y => ?_⟩
    obtain ⟨r, hr, hra⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp
      (Ideal.mem_comap.mp ha)
    rw [hCP a r hra, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
  rw [h0, Nat.cast_zero]

private theorem muDecompNmud_symbol_first {D : Type u} [CommRing D] (W : Ideal D) {r : D}
    (hr : r ∈ nonZeroDivisors D) (l : List D) :
    logSymbol (fun N _ _ => muDecompNmud_len W N) (r :: l) D =
      logSymbol (fun N _ _ => muDecompNmud_len W N) l (D ⧸ Ideal.span {r}) := by
  simp only [logSymbol]
  have hsub : Subsingleton (Submodule.torsionBy D D r) := by
    refine subsingleton_of_forall_eq 0 fun x => Subtype.ext ?_
    have hx := (Submodule.mem_torsionBy_iff _ _).mp x.2
    rw [smul_eq_mul] at hx
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hr).mp hx
  rw [muDecompNmud_symbol_subsingleton _ (fun N _ _ h => muDecompNmud_len_subsingleton W N h) l _
    hsub, sub_zero]
  apply muDecompNmud_symbol_congr _ (fun N N' _ _ _ _ f => muDecompNmud_len_equiv W N N' f) l
  refine Submodule.quotEquivOfEq _ _ ?_
  ext x
  rw [logBasicMu_mem_span_smul_top_iff, Ideal.mem_span_singleton']
  simp only [smul_eq_mul, mul_comm]

private theorem muDecompNmud_rename_congr {σ τ R : Type*} [CommSemiring R] (f g : σ → τ)
    [Filter.TendstoCofinite f] [Filter.TendstoCofinite g] (h : f = g)
    (p : MvPowerSeries σ R) : MvPowerSeries.rename f p = MvPowerSeries.rename g p := by
  subst h
  rfl

private def muDecompNmud_rho {R R' A : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    [CommRing A] [IsDomain A] {I : Ideal R} (φ : A →+* R ⧸ I) (S : Finset (Ideal R))
    (N : Type u) [AddCommGroup N] [Module R' N] : ℤ :=
  ∑ W ∈ S, muDecompNmud_rW φ W * muDecompNmud_lenVia (R := R) (R' := R') W N

end RankEqNmud2

end Additivity

section Germ

variable (D : Type u) [CommRing D] [IsLocalRing D] {s : ℕ} (e : Fin s → D)

def muDecompRanksAt (j : Fin s) : Set ℕ :=
  {r | ∃ (κ : Type u) (_ : Field κ) (n : ℕ)
      (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+* D ⧸ Ideal.span {e j}),
    ringKrullDim D = ((n + s : ℕ) : WithBot ℕ∞) ∧ Function.Injective ψ ∧ ψ.Finite ∧
    (∀ y : D ⧸ Ideal.span {e j}, ∃! c : κ,
      y - ψ (MvPowerSeries.C c) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _)) ∧
    (∀ i, ψ (MvPowerSeries.X (Sum.inl i)) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _)) ∧
    (∀ k, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k)) ∧
    (∃ t : Fin n → D, (∀ i, Ideal.Quotient.mk _ (t i) = ψ (MvPowerSeries.X (Sum.inl i))) ∧
      ∃ M : ℕ, (maximalIdeal D).map (logStratumMk D e) ^ (M + 1) =
        Ideal.span (Set.range fun i => logStratumMk D e (t i)) *
          (maximalIdeal D).map (logStratumMk D e) ^ M) ∧
    r = (letI := ψ.toModule; genericRank (MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ)
      (D ⧸ Ideal.span {e j}))}

theorem muDecomp_ranks_eq_iUnion : logMuRanks D e = ⋃ j, muDecompRanksAt D e j := by
  ext r
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨j, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, h⟩⟩

theorem muDecomp_quot_isLocalRing (W : Ideal D) [W.IsPrime] : IsLocalRing (D ⧸ W) :=
  IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective

def muDecompLocalMu [IsNoetherianRing D] (y W : Ideal D) [y.IsPrime] (hWy : W ≤ y) : ℕ :=
  haveI : (y.map (Ideal.Quotient.mk W)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  ClassDD.mu (logCompletion (Localization.AtPrime (y.map (Ideal.Quotient.mk W))))

def muDecompVarEmb {n : ℕ} {J : Finset (Fin s)} {j₀ : Fin s} (hj₀ : j₀ ∈ J) :
    Fin n ⊕ {k : Fin s // k ∉ J} → Fin n ⊕ {k : Fin s // k ≠ j₀} :=
  Sum.map id fun k => ⟨k.1, fun h => k.2 (h ▸ hj₀)⟩

theorem muDecomp_span_le {J : Finset (Fin s)} {j₀ : Fin s} (hj₀ : j₀ ∈ J) {W : Ideal D}
    (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W) : Ideal.span {e j₀} ≤ W :=
  (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem e hj₀))).trans hW.le

def muDecompSubMap {κ : Type u} [Field κ] {n : ℕ} {J : Finset (Fin s)} {j₀ : Fin s} (hj₀ : j₀ ∈ J)
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ →+* D ⧸ Ideal.span {e j₀})
    (W : Ideal D) (hW : Ideal.span {e j₀} ≤ W) :
    MvPowerSeries (Fin n ⊕ {k : Fin s // k ∉ J}) κ →+* D ⧸ W :=
  (Ideal.Quotient.factor hW).comp
    (ψ.comp (MvPowerSeries.rename (R := κ) (muDecompVarEmb (n := n) hj₀)).toRingHom)

def muDecompSubRank {κ : Type u} [Field κ] {n : ℕ} {J : Finset (Fin s)} {j₀ : Fin s}
    (hj₀ : j₀ ∈ J) (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ →+* D ⧸ Ideal.span {e j₀})
    (W : Ideal D) (hW : Ideal.span {e j₀} ≤ W) : ℕ :=
  letI := (muDecompSubMap D e hj₀ ψ W hW).toModule
  genericRank (MvPowerSeries (Fin n ⊕ {k : Fin s // k ∉ J}) κ) (D ⧸ W)

variable {D e} {p₀ N₀ : ℕ}

private theorem muDecompR_cancel {a : WithBot ℕ∞} {b c : ℕ}
    (h : a + (c : WithBot ℕ∞) = ((b + c : ℕ) : WithBot ℕ∞)) : a = b := by
  induction a using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add] at h
    exact absurd h WithBot.bot_ne_coe
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      rw [← WithBot.coe_natCast c, ← WithBot.coe_add, top_add, ← WithBot.coe_natCast] at h
      exact absurd (WithBot.coe_injective h) (ENat.top_ne_natCast _)
    | coe a =>
      have h' : a + c = b + c := by exact_mod_cast h
      have h'' : a = b := by omega
      subst h''
      rfl

private theorem muDecompR_maximal_le {n N : ℕ} (t : Fin n → D)
    (hred : (maximalIdeal D).map (logStratumMk D e) ^ (N + 1) =
      Ideal.span (Set.range fun i => logStratumMk D e (t i)) *
        (maximalIdeal D).map (logStratumMk D e) ^ N)
    (Q : Ideal D) [hQ : Q.IsPrime] (hQt : ∀ i, t i ∈ Q) (hQe : ∀ k, e k ∈ Q) :
    maximalIdeal D ≤ Q := by
  have hradQ : (Ideal.span (Set.range e)).radical ≤ Q :=
    hQ.radical_le_iff.2 (Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hQe k))
  have hspan : Ideal.span (Set.range fun i => logStratumMk D e (t i)) =
      (Ideal.span (Set.range t)).map (logStratumMk D e) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  intro x hx
  have hxS : logStratumMk D e x ∈ (maximalIdeal D).map (logStratumMk D e) :=
    Ideal.mem_map_of_mem _ hx
  have hpow := Ideal.pow_mem_pow hxS (N + 1)
  rw [hred, hspan] at hpow
  have hpow' : x ^ (N + 1) ∈ ((Ideal.span (Set.range t)).map (logStratumMk D e)).comap
      (logStratumMk D e) := by
    rw [Ideal.mem_comap, map_pow]
    exact Ideal.mul_le_left (I := Ideal.map (logStratumMk D e) (Ideal.span (Set.range t)))
      (J := Ideal.map (logStratumMk D e) (maximalIdeal D) ^ N) hpow
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker] at hpow'
  exact hQ.mem_of_pow_mem _ (sup_le (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hQt i)) hradQ hpow')

theorem muDecomp_ranksAt_nonempty (hD : IsLogGerm D e p₀ N₀) (j : Fin s) :
    (muDecompRanksAt D e j).Nonempty := by
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  set p := ringChar (ResidueField D) with hpdef
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩

  obtain ⟨hnt, hDD⟩ := logStratum_isClassDD hD
  obtain ⟨n, φS, hφS, -⟩ := ClassDD.exists_isReductionProjection hDD
  have hdimS : ringKrullDim (logStratum D e) = n := liftClassDD_ringKrullDim hDD hφS.isProjection
  have hdimSD : ringKrullDim (logStratum D e) + (s : WithBot ℕ∞) = ringKrullDim D := by
    rw [← hD.dim_quotient, ringKrullDim_quotient, ringKrullDim_quotient,
      PrimeSpectrum.zeroLocus_radical]
  have hdim : ringKrullDim D = ((n + s : ℕ) : WithBot ℕ∞) := by
    rw [← hdimSD, hdimS]
    push_cast
    rfl
  have hXS : ∀ i, φS (MvPowerSeries.X i) ∈ maximalIdeal (logStratum D e) := by
    intro i
    refine (mem_maximalIdeal _).2 fun hu => ?_
    have := hφS.isProjection.isLocalHom
    have hXu := isUnit_of_map_unit φS _ hu
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X] at hXu
    exact not_isUnit_zero hXu
  choose t ht using fun i => Ideal.Quotient.mk_surjective (φS (MvPowerSeries.X i))
  have htm : ∀ i, t i ∈ maximalIdeal D := by
    intro i
    by_contra h
    have hu := (IsLocalRing.notMem_maximalIdeal.1 h).map (logStratumMk D e)
    rw [show logStratumMk D e (t i) = φS (MvPowerSeries.X i) from ht i] at hu
    exact (mem_maximalIdeal _).1 (hXS i) hu
  obtain ⟨N, hred⟩ := hφS.exists_reduction
  have hproj : projectionIdeal (logStratum D e) φS =
      Ideal.span (Set.range fun i => logStratumMk D e (t i)) := by
    unfold projectionIdeal
    congr 1
    ext x
    simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, by rw [← hi]; exact ht i⟩, fun ⟨i, hi⟩ => ⟨i, by rw [← hi]; exact (ht i).symm⟩⟩
  have hmS : (maximalIdeal D).map (logStratumMk D e) = maximalIdeal (logStratum D e) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective

  have hne : Ideal.span {e j} ≠ ⊤ := fun h =>
    (mem_maximalIdeal _).1 (hD.mem_maximalIdeal j) (Ideal.span_singleton_eq_top.1 h)
  letI : IsLocalRing (D ⧸ Ideal.span {e j}) := sepFinite_quotient_isLocalRing _ hne
  have : IsNoetherianRing (D ⧸ Ideal.span {e j}) := Ideal.Quotient.isNoetherianRing _
  have : IsAdicComplete (maximalIdeal (D ⧸ Ideal.span {e j})) (D ⧸ Ideal.span {e j}) :=
    sepFinite_quotient_isAdicComplete _ hne
  have hmA : (maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span {e j})) =
      maximalIdeal (D ⧸ Ideal.span {e j}) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hpA : ((p : ℕ) : D) ∈ Ideal.span {e j} := by
    rcases hD.vertical with h | ⟨_, h⟩
    · rw [h]; exact Ideal.zero_mem _
    · exact h j
  have : CharP (D ⧸ Ideal.span {e j}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]; exact hpA)
  have : CharP (ResidueField (D ⧸ Ideal.span {e j})) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      rw [← map_natCast (residue _), ← map_natCast (Ideal.Quotient.mk _),
        Ideal.Quotient.eq_zero_iff_mem.mpr hpA, map_zero])
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := D ⧸ Ideal.span {e j})

  let σ := Fin n ⊕ {k : Fin s // k ≠ j}
  let m := Fintype.card σ
  let eσ : σ ≃ Fin m := Fintype.equivFin σ
  let yσ : σ → D ⧸ Ideal.span {e j} :=
    Sum.elim (fun a => Ideal.Quotient.mk _ (t a)) (fun k => Ideal.Quotient.mk _ (e k.1))
  have hyσ : ∀ v, yσ v ∈ maximalIdeal (D ⧸ Ideal.span {e j}) := by
    rw [← hmA]
    rintro (a | k)
    · exact Ideal.mem_map_of_mem _ (htm a)
    · exact Ideal.mem_map_of_mem _ (hD.mem_maximalIdeal k.1)
  let y : Fin m → D ⧸ Ideal.span {e j} := fun i => yσ (eσ.symm i)
  obtain ⟨Φ, ⟨hΦC, hΦX, -⟩, -⟩ :=
    substitution_existsUnique ι (maximalIdeal (D ⧸ Ideal.span {e j})) y (fun i => hyσ _)

  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact j.elim0)
  have hm : m = n + (s - 1) := by
    simp only [m, σ, Fintype.card_sum, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have hn : ringKrullDim (D ⧸ Ideal.span {e j}) = (m : WithBot ℕ∞) := by
    have h1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (logBasicMu_mem_nonZeroDivisors hD j) (hD.mem_maximalIdeal j)
    rw [hdim, show n + s = m + 1 by omega] at h1
    exact muDecompR_cancel (c := 1) (by exact_mod_cast h1)

  have hrad : (Ideal.span (Set.range y)).radical = maximalIdeal (D ⧸ Ideal.span {e j}) := by
    refine le_antisymm ((maximalIdeal.isMaximal _).isPrime.radical_le_iff.mpr
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hyσ _))) ?_
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hPy, hP⟩ => ?_
    have hmemP : ∀ v, yσ v ∈ P := fun v =>
      hPy (Ideal.subset_span ⟨eσ v, by simp [y]⟩)
    set Q := P.comap (Ideal.Quotient.mk (Ideal.span {e j}))
    have hQ : Q.IsPrime := Ideal.IsPrime.comap _
    have hQe : ∀ k, e k ∈ Q := by
      intro k
      by_cases hk : k = j
      · subst hk
        show Ideal.Quotient.mk _ (e k) ∈ P
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
        exact P.zero_mem
      · exact hmemP (Sum.inr ⟨k, hk⟩)
    have hQt : ∀ i, t i ∈ Q := fun i => hmemP (Sum.inl i)
    have hmQ : maximalIdeal D ≤ Q := muDecompR_maximal_le t (by rw [hmS, ← hproj]; exact hred) Q hQt hQe
    rw [← hmA, Ideal.map_le_iff_le_comap]
    exact hmQ
  obtain ⟨hfin, hinj⟩ := cohen_finite_injective ι hι hn y (fun i => hyσ _) hrad Φ hΦC hΦX

  let ψ : MvPowerSeries σ (ResidueField (D ⧸ Ideal.span {e j})) →+* D ⧸ Ideal.span {e j} :=
    Φ.comp (MvPowerSeries.renameEquiv _ eσ).toRingEquiv.toRingHom
  have hψC : ∀ c, ψ (MvPowerSeries.C c) = ι c := fun c => by
    show Φ (MvPowerSeries.rename eσ (MvPowerSeries.C c)) = ι c
    rw [MvPowerSeries.rename_C]
    exact RingHom.congr_fun hΦC c
  have hψX : ∀ v, ψ (MvPowerSeries.X v) = yσ v := fun v => by
    show Φ (MvPowerSeries.rename eσ (MvPowerSeries.X v)) = yσ v
    rw [MvPowerSeries.rename_X, hΦX]
    simp only [y, Equiv.symm_apply_apply]
  refine ⟨_, ResidueField (D ⧸ Ideal.span {e j}), inferInstance, n, ψ, hdim,
    hinj.comp (MvPowerSeries.renameEquiv _ eσ).injective,
    hfin.comp (RingHom.Finite.of_surjective _ (MvPowerSeries.renameEquiv _ eσ).surjective),
    ?_, ?_, ?_, ⟨t, fun i => (hψX (Sum.inl i)).symm, N, ?_⟩, rfl⟩
  · intro a
    refine ⟨residue _ a, ?_, fun c hc => ?_⟩
    · beta_reduce
      rw [hψC, hmA, ← residue_eq_zero_iff, map_sub, hι, sub_self]
    · beta_reduce at hc
      rw [hψC, hmA, ← residue_eq_zero_iff, map_sub, hι, sub_eq_zero] at hc
      exact hc.symm
  · intro i
    rw [hψX]
    exact Ideal.mem_map_of_mem _ (htm i)
  · intro k
    rw [hψX]
    rfl
  · rw [hmS, ← hproj]
    exact hred

theorem muDecomp_rank_eq (hD : IsLogGerm D e p₀ N₀) {J : Finset (Fin s)} {j₀ : Fin s}
    (hj₀ : j₀ ∈ J) {κ : Type u} [Field κ] {n : ℕ}
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ →+* D ⧸ Ideal.span {e j₀})
    (hψfin : ψ.Finite) (hψe : ∀ k, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k)) :
    (letI := ψ.toModule;
      (genericRank (MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ) (D ⧸ Ideal.span {e j₀}) : ℤ)) =
      ∑ᶠ (W : Ideal D) (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W),
        (haveI := hW.isPrime; muDecompMult (muDecompList e J j₀) W) *
          (muDecompSubRank D e hj₀ ψ W (muDecomp_span_le D e hj₀ hW) : ℤ) := by
  have : IsNoetherianRing D := hD.isNoetherianRing
  have hle : Ideal.span {e j₀} ≤ Ideal.span (e '' ↑J) :=
    Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem e hj₀))
  set U : Finset (Fin s) := Finset.univ.filter (fun k => k ∉ J) with hUdef
  have hjU : j₀ ∉ U := by simp [hUdef, hj₀]
  have hU : U = Finset.univ.erase j₀ \ ((J.erase j₀).sort (· ≤ ·)).toFinset := by
    ext x
    by_cases hx : x = j₀
    · rw [hx]
      simp [hUdef, hj₀]
    · simp [hUdef, hx]
  have : IsDomain (MvPowerSeries (Fin n ⊕ {k // k ∈ U}) κ) := NoZeroDivisors.to_isDomain _
  set φU : MvPowerSeries (Fin n ⊕ {k // k ∈ U}) κ →+* D ⧸ Ideal.span (e '' ↑J) :=
    (Ideal.Quotient.factor hle).comp (logBasicMuRestr ψ hjU) with hφUdef
  have hφU : φU.Finite := by
    letI : Module (D ⧸ Ideal.span {e j₀}) (D ⧸ Ideal.span (e '' ↑J)) :=
      (Ideal.Quotient.factor hle).toModule
    have : Module.Finite (D ⧸ Ideal.span {e j₀}) (D ⧸ Ideal.span (e '' ↑J)) :=
      RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)
    exact logBasicMu_finite ψ hψfin hψe hjU (D ⧸ Ideal.span (e '' ↑J)) (by
      intro x hx m
      have hxJ : x ∈ J := by simpa [hUdef] using hx
      show Ideal.Quotient.factor hle (Ideal.Quotient.mk _ (e x)) * m = 0
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_image_of_mem e (Finset.mem_coe.mpr hxJ))), zero_mul])
  set S := (muDecompNmud_gen_finite φU hφU).toFinset with hSdef
  have hρ : ∀ (N : Type u) [AddCommGroup N] [Module (D ⧸ Ideal.span {e j₀}) N]
      [Module.Finite (D ⧸ Ideal.span {e j₀}) N],
      (∀ x, x ∉ U → ∀ m : N, Ideal.Quotient.mk (Ideal.span {e j₀}) (e x) • m = 0) →
        muDecompNmud_rho (R := D) (R' := D ⧸ Ideal.span {e j₀}) φU S N = logBasicMuR ψ hjU N := by
    intro N _ _ _ hkill
    letI : Module D N := Module.compHom N (algebraMap D (D ⧸ Ideal.span {e j₀}))
    have : IsScalarTower D (D ⧸ Ideal.span {e j₀}) N :=
      ⟨fun r d x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
    have : Module.Finite D (D ⧸ Ideal.span {e j₀}) :=
      Module.Finite.of_surjective (Algebra.linearMap D _) Ideal.Quotient.mk_surjective
    have : Module.Finite D N := Module.Finite.trans (D ⧸ Ideal.span {e j₀}) N
    letI : Module (MvPowerSeries (Fin n ⊕ {k // k ∈ U}) κ) N :=
      Module.compHom N (logBasicMuRestr ψ hjU)
    have hI : ∀ x : N, ∀ i ∈ Ideal.span (e '' ↑J), i • x = 0 := by
      intro x i hi
      induction hi using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨z, hz, rfl⟩ := hy
        show Ideal.Quotient.mk (Ideal.span {e j₀}) (e z) • x = 0
        by_cases hzj : z = j₀
        · rw [hzj, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_smul]
        · exact hkill z (by simpa [hUdef] using hz) x
      | zero => exact zero_smul _ x
      | add a b _ _ ha hb => rw [add_smul, ha, hb, add_zero]
      | smul a b _ hb => rw [smul_eq_mul, mul_smul, hb, smul_zero]
    have hC : ∀ (a : MvPowerSeries (Fin n ⊕ {k // k ∈ U}) κ) (r : D),
        Ideal.Quotient.mk (Ideal.span (e '' ↑J)) r = φU a → ∀ x : N, a • x = r • x := by
      intro a r hr x
      show logBasicMuRestr ψ hjU a • x = algebraMap D (D ⧸ Ideal.span {e j₀}) r • x
      obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (logBasicMuRestr ψ hjU a)
      have h1 : Ideal.Quotient.mk (Ideal.span (e '' ↑J)) d = Ideal.Quotient.mk _ r := by
        rw [hr, hφUdef, RingHom.comp_apply, ← hd, Ideal.Quotient.factor_mk]
      rw [← hd, ← sub_eq_zero, ← sub_smul, Ideal.Quotient.algebraMap_eq, ← map_sub]
      exact hI x _ (Ideal.Quotient.eq.mp h1)
    have G : (logBasicMuR ψ hjU N : ℤ) =
        ∑ W ∈ S, muDecompNmud_len W N * muDecompNmud_rW φU W :=
      (muDecompNmud_gen_main φU hφU (N := N) inferInstance hI).2 hC
    rw [G]
    exact Finset.sum_congr rfl fun W _ => mul_comm _ _
  have hA : ((letI := ψ.toModule; genericRank (MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ)
      (D ⧸ Ideal.span {e j₀}) : ℕ) : ℤ) =
      (logBasicMuR ψ (Finset.notMem_erase j₀ Finset.univ) (D ⧸ Ideal.span {e j₀}) : ℤ) := by
    rw [muDecompNmud_rank_top (e := e) (j := j₀) ψ]
  have hB := muDecompNmud_peel_list ψ hψfin hψe (fun N _ _ => muDecompNmud_rho (R := D) (R' := D ⧸ Ideal.span {e j₀}) φU S N)
    U hjU hρ ((J.erase j₀).sort (· ≤ ·)) (Finset.univ.erase j₀) (Finset.notMem_erase j₀ Finset.univ)
    (Finset.sort_nodup _ _) (fun k hk => by
      rw [Finset.mem_sort, Finset.mem_erase] at hk
      exact Finset.mem_erase.mpr ⟨hk.1, Finset.mem_univ _⟩) hU (D ⧸ Ideal.span {e j₀}) (by
      intro x hx m
      have hxj : x = j₀ := by simpa using hx
      rw [hxj, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_smul])
  have hlist : (((J.erase j₀).sort (· ≤ ·)).map fun k => Ideal.Quotient.mk (Ideal.span {e j₀}) (e k)) =
      (((J.erase j₀).sort (· ≤ ·)).map e).map (algebraMap D (D ⧸ Ideal.span {e j₀})) := by
    rw [List.map_map]
    rfl
  have hsum : logSymbol (fun N _ _ => muDecompNmud_rho (R := D) (R' := D ⧸ Ideal.span {e j₀}) φU S N)
      ((((J.erase j₀).sort (· ≤ ·)).map e).map (algebraMap D (D ⧸ Ideal.span {e j₀})))
      (D ⧸ Ideal.span {e j₀}) =
      ∑ W ∈ S, muDecompNmud_rW φU W * logSymbol (fun N _ _ => muDecompNmud_lenVia (R := D) (R' := D ⧸ Ideal.span {e j₀}) W N)
        ((((J.erase j₀).sort (· ≤ ·)).map e).map (algebraMap D (D ⧸ Ideal.span {e j₀})))
        (D ⧸ Ideal.span {e j₀}) :=
    muDecompNmud_symbol_sum S (fun W => muDecompNmud_rW φU W)
      (fun W N _ _ => muDecompNmud_lenVia (R := D) (R' := D ⧸ Ideal.span {e j₀}) W N) _ _
  have hWs : ∀ W : Ideal D, logSymbol (fun N _ _ => muDecompNmud_lenVia (R := D) (R' := D ⧸ Ideal.span {e j₀}) W N)
      ((((J.erase j₀).sort (· ≤ ·)).map e).map (algebraMap D (D ⧸ Ideal.span {e j₀})))
      (D ⧸ Ideal.span {e j₀}) =
      logSymbol (fun N _ _ => muDecompNmud_len W N) (e j₀ :: ((J.erase j₀).sort (· ≤ ·)).map e) D := by
    intro W
    rw [muDecompNmud_symbol_first W (logBasicMu_mem_nonZeroDivisors hD j₀)]
    exact muDecompNmud_symbol_restrict (fun N _ _ => muDecompNmud_len W N)
      (fun N N' _ _ _ _ f => muDecompNmud_len_equiv W N N' f) _ _
  rw [hA, hB, hlist, hsum, Finset.sum_congr rfl (fun W _ => by rw [hWs W])]
  have hMin : {W : Ideal D | (Ideal.span (e '' ↑J)).IsMinimalPrime W}.Finite := by
    have := (minimalPrimes.finite_of_isNoetherianRing (D ⧸ Ideal.span (e '' ↑J))).image
      (Ideal.comap (Ideal.Quotient.mk (Ideal.span (e '' ↑J))))
    rwa [← Ideal.minimalPrimes_eq_comap] at this
  have hsubRank : ∀ W (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W),
      (muDecompSubRank D e hj₀ ψ W (muDecomp_span_le D e hj₀ hW) : ℤ) = muDecompNmud_rW φU W := by
    intro W hW
    simp only [muDecompNmud_rW, dif_pos hW.le]
    unfold muDecompSubRank
    congr 1
    let σ : Fin n ⊕ {k : Fin s // k ∉ J} ≃ Fin n ⊕ {k // k ∈ U} :=
      Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun k => by simp [hUdef])
    letI := (muDecompSubMap D e hj₀ ψ W (muDecomp_span_le D e hj₀ hW)).toModule
    letI := ((Ideal.Quotient.factor hW.le).comp φU).toModule
    refine logBasicMu_genericRank_congr (MvPowerSeries.renameEquiv κ σ).toRingEquiv.toRingHom
      (MvPowerSeries.renameEquiv κ σ).bijective (AddEquiv.refl _) fun a m => ?_
    show muDecompSubMap D e hj₀ ψ W (muDecomp_span_le D e hj₀ hW) a * m =
      ((Ideal.Quotient.factor hW.le).comp φU) (MvPowerSeries.rename σ a) * m
    congr 1
    simp only [muDecompSubMap, hφUdef, logBasicMuRestr, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.rename_rename,
      Ideal.Quotient.factor_comp_apply]
    rw [muDecompNmud_rename_congr (⇑(logBasicMuEmb (n := n) hjU) ∘ ⇑σ) (muDecompVarEmb (n := n) hj₀)
      (funext fun x => by rcases x with i | k <;> rfl) a]
  have hR : (∑ᶠ (W : Ideal D) (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W),
      (haveI := hW.isPrime; muDecompMult (muDecompList e J j₀) W) *
        (muDecompSubRank D e hj₀ ψ W (muDecomp_span_le D e hj₀ hW) : ℤ)) =
      ∑ᶠ W ∈ {W : Ideal D | (Ideal.span (e '' ↑J)).IsMinimalPrime W}, muDecompNmud_rW φU W *
        logSymbol (fun N _ _ => muDecompNmud_len W N) (e j₀ :: ((J.erase j₀).sort (· ≤ ·)).map e) D := by
    refine finsum_congr fun W => finsum_congr fun hW => ?_
    rw [hsubRank W hW, mul_comm]
    congr 1
    have := hW.isPrime
    unfold muDecompMult muDecompList
    congr 1
    funext N _ _
    rw [muDecompNmud_len_eq]
    rfl
  rw [hR, finsum_mem_eq_finite_toFinset_sum _ hMin]
  apply Finset.sum_subset
  · intro W hW
    rw [Set.Finite.mem_toFinset] at hW ⊢
    obtain ⟨hWp, hIW, hW0⟩ := hW
    exact ⟨⟨hWp, hIW⟩, fun Q hQ hQW => by
      haveI := hQ.1
      exact (muDecompNmud_gen_eq_of_le φU hφU hQ.2 hW0 hQW).ge⟩
  · intro W hWmin hWS
    rw [Set.Finite.mem_toFinset] at hWmin hWS
    have := hWmin.isPrime
    rw [muDecompNmud_gen_rW_zero φU hφU hWmin.le (fun h => hWS ⟨hWmin.isPrime, hWmin.le, h⟩),
      zero_mul]

private def muDecompS_seriesEquiv {κ κ' : Type u} [Field κ] [Field κ'] {σ τ : Type*}
    (lk : κ' ≃+* κ) (eσ : τ ≃ σ) : MvPowerSeries τ κ' ≃+* MvPowerSeries σ κ :=
  (RingEquiv.ofRingHom (MvPowerSeries.map (lk : κ' →+* κ)) (MvPowerSeries.map (lk.symm : κ →+* κ'))
    (by ext p x; simp) (by ext p x; simp)).trans
    (MvPowerSeries.renameEquiv κ eσ).toRingEquiv

private theorem muDecompS_seriesEquiv_C {κ κ' : Type u} [Field κ] [Field κ'] {σ τ : Type*}
    (lk : κ' ≃+* κ) (eσ : τ ≃ σ) (c : κ') :
    muDecompS_seriesEquiv lk eσ (MvPowerSeries.C c) = MvPowerSeries.C (lk c) := by
  simp [muDecompS_seriesEquiv, MvPowerSeries.map_C]

private theorem muDecompS_seriesEquiv_X {κ κ' : Type u} [Field κ] [Field κ'] {σ τ : Type*}
    (lk : κ' ≃+* κ) (eσ : τ ≃ σ) (i : τ) :
    muDecompS_seriesEquiv lk eσ (MvPowerSeries.X i) = MvPowerSeries.X (eσ i) := by
  simp [muDecompS_seriesEquiv, MvPowerSeries.map_X]

private theorem muDecompS_cancel {a : WithBot ℕ∞} {b c : ℕ}
    (h : a + (c : WithBot ℕ∞) = ((b + c : ℕ) : WithBot ℕ∞)) : a = b := by
  induction a using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add] at h
    exact absurd h WithBot.bot_ne_coe
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      rw [← WithBot.coe_natCast c, ← WithBot.coe_add, top_add, ← WithBot.coe_natCast] at h
      exact absurd (WithBot.coe_injective h) (ENat.top_ne_natCast _)
    | coe a =>
      have h' : a + c = b + c := by exact_mod_cast h
      have h'' : a = b := by omega
      subst h''
      rfl

theorem muDecomp_mu_le_subRank (hD : IsLogGerm D e p₀ N₀) {J : Finset (Fin s)} {j₀ : Fin s}
    (hj₀ : j₀ ∈ J) {κ : Type u} [Field κ] {n : ℕ}
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ →+* D ⧸ Ideal.span {e j₀})
    (hdim : ringKrullDim D = ((n + s : ℕ) : WithBot ℕ∞)) (hψinj : Function.Injective ψ)
    (hψfin : ψ.Finite)
    (hψC : ∀ y : D ⧸ Ideal.span {e j₀}, ∃! c : κ,
      y - ψ (MvPowerSeries.C c) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _))
    (hψt : ∀ i, ψ (MvPowerSeries.X (Sum.inl i)) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _))
    (hψe : ∀ k, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k))
    {W : Ideal D} (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W) :
    haveI := hW.isPrime; haveI := muDecomp_quot_isLocalRing D W
    ClassDD.mu (D ⧸ W) ≤ muDecompSubRank D e hj₀ ψ W (muDecomp_span_le D e hj₀ hW) := by
  haveI := hW.isPrime
  haveI := muDecomp_quot_isLocalRing D W
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  have hsp := muDecomp_span_le D e hj₀ hW
  set S := D ⧸ W
  have : IsNoetherianRing S := Ideal.Quotient.isNoetherianRing _
  have : IsAdicComplete (maximalIdeal S) S :=
    sepFinite_quotient_isAdicComplete W (Ideal.IsPrime.ne_top inferInstance)
  set φ := muDecompSubMap D e hj₀ ψ W hsp with hφdef

  have hfac : ∀ z ∈ (maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span {e j₀})),
      Ideal.Quotient.factor hsp z ∈ maximalIdeal S := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hz
    rw [Ideal.Quotient.factor_mk, ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk W)
      Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ hx
  have hφC : ∀ c, φ (MvPowerSeries.C c) = Ideal.Quotient.factor hsp (ψ (MvPowerSeries.C c)) := by
    intro c
    simp [hφdef, muDecompSubMap]
  have hφX : ∀ v, φ (MvPowerSeries.X v) =
      Ideal.Quotient.factor hsp (ψ (MvPowerSeries.X (muDecompVarEmb (n := n) hj₀ v))) := by
    intro v
    simp [hφdef, muDecompSubMap]

  let f0 : κ →+* ResidueField S := (residue S).comp (φ.comp MvPowerSeries.C)
  have hf0 : Function.Bijective f0 := by
    refine ⟨f0.injective, fun a => ?_⟩
    obtain ⟨z, rfl⟩ := residue_surjective a
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨c, hc, -⟩ := hψC (Ideal.Quotient.mk _ d)
    refine ⟨c, ?_⟩
    have h1 := hfac _ hc
    rw [map_sub, Ideal.Quotient.factor_mk] at h1
    simp only [f0, RingHom.comp_apply]
    rw [hφC c, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact h1
  let lam : κ ≃+* ResidueField S := RingEquiv.ofBijective f0 hf0
  let σ := Fin n ⊕ {k : Fin s // k ∉ J}
  let m := Fintype.card σ
  let eσ : Fin m ≃ σ := (Fintype.equivFin σ).symm
  let θ : MvPowerSeries (Fin m) (ResidueField S) ≃+* MvPowerSeries σ κ :=
    muDecompS_seriesEquiv lam.symm eσ
  let Φ : MvPowerSeries (Fin m) (ResidueField S) →+* S := φ.comp (θ : _ →+* _)
  let ιS : ResidueField S →+* S := Φ.comp MvPowerSeries.C
  have hιS : ∀ c, residue S (ιS c) = c := by
    intro c
    simp only [ιS, Φ, RingHom.comp_apply, RingEquiv.coe_toRingHom, θ, muDecompS_seriesEquiv_C]
    exact lam.apply_symm_apply c
  let t : Fin m → S := fun i => Φ (MvPowerSeries.X i)
  have hΦX : ∀ i, Φ (MvPowerSeries.X i) = t i := fun _ => rfl
  have hte : ∀ v : σ, φ (MvPowerSeries.X v) ∈ maximalIdeal S := by
    rintro (a | ⟨k, hk⟩)
    · rw [hφX]
      exact hfac _ (hψt a)
    · rw [hφX]
      simp only [muDecompVarEmb, Sum.map_inr]
      rw [hψe, Ideal.Quotient.factor_mk, ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk W)
        Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ (hD.mem_maximalIdeal k)
  have ht : ∀ i, t i ∈ maximalIdeal S := by
    intro i
    simp only [t, Φ, RingHom.comp_apply, RingEquiv.coe_toRingHom, θ, muDecompS_seriesEquiv_X]
    exact hte _
  have htv : ∀ v : σ, φ (MvPowerSeries.X v) = t (eσ.symm v) := by
    intro v
    simp only [t, Φ, RingHom.comp_apply, RingEquiv.coe_toRingHom, θ, muDecompS_seriesEquiv_X,
      Equiv.apply_symm_apply]

  have hJs : J.card ≤ s := by simpa using Finset.card_le_univ J
  have hcard : m = n + (s - J.card) := by
    simp only [m, σ, Fintype.card_sum, Fintype.card_fin]
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hn : ringKrullDim S = (m : WithBot ℕ∞) := by
    have h1 := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD J hW
    rw [hdim, show n + s = m + J.card by omega] at h1
    exact muDecompS_cancel h1

  have hrad : (Ideal.span (Set.range t)).radical = maximalIdeal S := by
    refine le_antisymm ((maximalIdeal.isMaximal S).isPrime.radical_le_iff.mpr
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact ht i))) ?_
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hPt, hP⟩ => ?_
    let χ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ →+* S :=
      (Ideal.Quotient.factor hsp).comp ψ
    have hχfin : χ.Finite :=
      (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective hsp)).comp hψfin
    have hcomap : P.comap χ = maximalIdeal _ := by
      refine le_antisymm (le_maximalIdeal (Ideal.IsPrime.comap χ (hK := hP)).ne_top) ?_
      rw [lengthBounds_maximalIdeal_eq_span, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      show χ (MvPowerSeries.X v) ∈ P
      rcases v with a | ⟨k, hk⟩
      · have h := htv (Sum.inl a)
        rw [hφX] at h
        simp only [muDecompVarEmb, Sum.map_inl, id] at h
        show Ideal.Quotient.factor hsp (ψ (MvPowerSeries.X (Sum.inl a))) ∈ P
        rw [h]
        exact hPt (Ideal.subset_span ⟨_, rfl⟩)
      · by_cases hkJ : k ∈ J
        · show Ideal.Quotient.factor hsp (ψ (MvPowerSeries.X (Sum.inr ⟨k, hk⟩))) ∈ P
          rw [hψe, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr
            (hW.le (Ideal.subset_span (Set.mem_image_of_mem e hkJ)))]
          exact P.zero_mem
        · have h := htv (Sum.inr ⟨k, hkJ⟩)
          rw [hφX] at h
          simp only [muDecompVarEmb, Sum.map_inr] at h
          show Ideal.Quotient.factor hsp (ψ (MvPowerSeries.X (Sum.inr ⟨k, hk⟩))) ∈ P
          rw [h]
          exact hPt (Ideal.subset_span ⟨_, rfl⟩)
    have hPmax : P.IsMaximal := by
      refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' χ hχfin.to_isIntegral P ?_
      rw [hcomap]
      exact maximalIdeal.isMaximal _
    exact le_of_eq (IsLocalRing.eq_maximalIdeal hPmax).symm
  obtain ⟨hfin, hinj⟩ := cohen_finite_injective ιS hιS hn t ht hrad Φ rfl hΦX
  have hproj : IsProjection S Φ :=
    { injective := hinj
      isLocalHom := RingHom.IsIntegral.isLocalHom hfin.to_isIntegral hinj
      residue_apply_C := hιS
      finite := hfin }
  refine (ClassDD.mu_le hproj).trans (le_of_eq ?_)
  have hφfin : φ.Finite := by
    have h : φ = Φ.comp (θ.symm : _ →+* _) := by
      ext x
      simp [Φ]
    rw [h]
    exact hfin.comp (RingHom.Finite.of_surjective _ θ.symm.surjective)
  unfold projectionRank muDecompSubRank
  exact logTransport_genericRank_base θ φ hφfin

private theorem muDecompMud2_symbol_congr {R : Type u} [CommRing R]
    (ρ : (M : Type u) → [AddCommGroup M] → [Module R M] → ℤ)
    (hρ : ∀ (N N' : Type u) [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'],
      (N ≃ₗ[R] N') → ρ N = ρ N') (l : List R) :
    ∀ (N N' : Type u) [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'],
      (N ≃ₗ[R] N') → logSymbol ρ l N = logSymbol ρ l N' := by
  induction l with
  | nil =>
    intro N N' _ _ _ _ f
    exact hρ N N' f
  | cons r l ih =>
    intro N N' _ _ _ _ f
    simp only [logSymbol]
    have h1 : ((Ideal.span {r}) • (⊤ : Submodule R N)).map (f : N →ₗ[R] N') =
        (Ideal.span {r}) • (⊤ : Submodule R N') := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
    have h2 : (Submodule.torsionBy R N r).map (f : N →ₗ[R] N') = Submodule.torsionBy R N' r := by
      ext x
      rw [Submodule.mem_map_equiv, Submodule.mem_torsionBy_iff, Submodule.mem_torsionBy_iff,
        ← map_smul, LinearEquiv.map_eq_zero_iff]
    rw [ih _ _ (Submodule.Quotient.equiv _ _ f h1), ih _ _ (f.submoduleMap _ ≪≫ₗ LinearEquiv.ofEq _ _ h2)]

private theorem muDecompMud2_symbol_mul {R : Type u} [CommRing R]
    (ρ : (M : Type u) → [AddCommGroup M] → [Module R M] → ℤ) (c : ℤ) (l : List R) :
    ∀ (N : Type u) [AddCommGroup N] [Module R N],
      logSymbol (fun M _ _ => ρ M * c) l N = logSymbol ρ l N * c := by
  induction l with
  | nil => intro N _ _; rfl
  | cons r l ih =>
    intro N _ _
    simp only [logSymbol]
    rw [ih, ih, sub_mul]

private theorem muDecompMud2_length_congr {R : Type u} [CommRing R] (W : Ideal R) [W.IsPrime]
    (N N' : Type u) [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (f : N ≃ₗ[R] N') : muDecompLength W N = muDecompLength W N' := by
  unfold muDecompLength
  rw [((LocalizedModule.equivTensorProduct W.primeCompl N) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) f ≪≫ₗ
    (LocalizedModule.equivTensorProduct W.primeCompl N').symm).length_eq]

open TensorProduct in
private theorem muDecompMud2_length_tensor {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]
    [Module.Flat A C] (W : Ideal A) [W.IsPrime] (W' : Ideal C) [W'.IsPrime]
    (hW : W'.comap (algebraMap A C) = W) (N : Type u) [AddCommGroup N] [Module A N] :
    muDecompLength W' (C ⊗[A] N) =
      muDecompLength W N * muDecompLength W' (C ⧸ W.map (algebraMap A C)) := by
  haveI : W'.LiesOver W := ⟨hW.symm⟩
  letI := Localization.AtPrime.algebraOfLiesOver W W'
  haveI : IsLocalHom (algebraMap (Localization.AtPrime W) (Localization.AtPrime W')) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  let e1 : LocalizedModule W'.primeCompl (C ⊗[A] N) ≃ₗ[Localization.AtPrime W']
      Localization.AtPrime W' ⊗[Localization.AtPrime W] LocalizedModule W.primeCompl N :=
    LocalizedModule.equivTensorProduct W'.primeCompl (C ⊗[A] N) ≪≫ₗ
      TensorProduct.AlgebraTensorModule.cancelBaseChange A C (Localization.AtPrime W')
        (Localization.AtPrime W') N ≪≫ₗ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime W)
        (Localization.AtPrime W') (Localization.AtPrime W') N).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _)
        (LocalizedModule.equivTensorProduct W.primeCompl N).symm
  have hI : (W.map (algebraMap A C)).map (algebraMap C (Localization.AtPrime W')) =
      (maximalIdeal (Localization.AtPrime W)).map
        (algebraMap (Localization.AtPrime W) (Localization.AtPrime W')) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  let e2 : LocalizedModule W'.primeCompl (C ⧸ W.map (algebraMap A C)) ≃ₗ[Localization.AtPrime W']
      Localization.AtPrime W' ⧸ (maximalIdeal (Localization.AtPrime W)).map
        (algebraMap (Localization.AtPrime W) (Localization.AtPrime W')) :=
    LocalizedModule.equivTensorProduct W'.primeCompl _ ≪≫ₗ
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (Localization.AtPrime W')
        (W.map (algebraMap A C))).symm.toLinearEquiv ≪≫ₗ
      Submodule.quotEquivOfEq _ _ hI
  unfold muDecompLength
  rw [e1.length_eq, e2.length_eq, IsLocalRing.length_baseChange, ENat.toNat_mul]
  push_cast
  rfl

private theorem muDecompMud2_list {A C : Type u} [CommRing A] [CommRing C] [Algebra A C] {m : ℕ}
    (f : Fin m → A) {J : Finset (Fin m)} {j₀ : Fin m} (hj₀ : j₀ ∈ J) :
    muDecompList (fun k : Fin J.card => algebraMap A C (f (J.orderEmbOfFin rfl k)))
        Finset.univ ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩) =
      (muDecompList f J j₀).map (algebraMap A C) := by
  set j₀' := (J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩ with hj₀'
  have hemb : ∀ k, J.orderEmbOfFin rfl k = ((J.orderIsoOfFin rfl k : J) : Fin m) := fun k =>
    Finset.coe_orderIsoOfFin_apply J rfl k
  have h0 : J.orderEmbOfFin rfl j₀' = j₀ := by
    rw [hemb, hj₀', OrderIso.apply_symm_apply]
  have hset : (Finset.univ.erase j₀').map (J.orderEmbOfFin rfl).toEmbedding = J.erase j₀ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨fun h => hk ((J.orderEmbOfFin rfl).injective (h.trans h0.symm)), ?_⟩
      rw [hemb]
      exact (J.orderIsoOfFin rfl k).2
    · rintro ⟨hx, hxJ⟩
      refine ⟨(J.orderIsoOfFin rfl).symm ⟨x, hxJ⟩, fun h => hx ?_, ?_⟩
      · have := congrArg (J.orderEmbOfFin rfl) h
        rw [h0, hemb, OrderIso.apply_symm_apply] at this
        exact this
      · rw [hemb, OrderIso.apply_symm_apply]
  have hsort : ((Finset.univ.erase j₀').sort (· ≤ ·)).map (J.orderEmbOfFin rfl) =
      (J.erase j₀).sort (· ≤ ·) := by
    rw [← hset]
    exact Finset.map_sort _ _ _ _ fun a _ b _ => (J.orderEmbOfFin rfl).le_iff_le.symm
  unfold muDecompList
  rw [List.map_cons, ← hsort, List.map_map, List.map_map]
  congr 1
  show algebraMap A C (f (J.orderEmbOfFin rfl j₀')) = _
  rw [h0]

private theorem muDecompMud2_symbol_subsingleton {R : Type u} [CommRing R]
    (ρ : (M : Type u) → [AddCommGroup M] → [Module R M] → ℤ)
    (hρ : ∀ (N : Type u) [AddCommGroup N] [Module R N], Subsingleton N → ρ N = 0) (l : List R) :
    ∀ (N : Type u) [AddCommGroup N] [Module R N], Subsingleton N → logSymbol ρ l N = 0 := by
  induction l with
  | nil => intro N _ _ h; exact hρ N h
  | cons r l ih =>
    intro N _ _ h
    simp only [logSymbol]
    rw [ih _ inferInstance, ih _ inferInstance, sub_zero]

private theorem muDecompMud2_length_tensor_local {R0 B : Type u} [CommRing R0] [CommRing B]
    [IsLocalRing B] (W : Ideal R0) [W.IsPrime] [Algebra R0 B] [Algebra (Localization.AtPrime W) B]
    [IsScalarTower R0 (Localization.AtPrime W) B] [IsLocalHom (algebraMap (Localization.AtPrime W) B)]
    [Module.Flat (Localization.AtPrime W) B] (N : Type u) [AddCommGroup N] [Module R0 N] :
    ((Module.length B (TensorProduct R0 B N)).toNat : ℤ) = muDecompLength W N *
      ((Module.length B (B ⧸ (maximalIdeal (Localization.AtPrime W)).map
        (algebraMap (Localization.AtPrime W) B))).toNat : ℤ) := by
  let e1 : TensorProduct R0 B N ≃ₗ[B]
      TensorProduct (Localization.AtPrime W) B (LocalizedModule W.primeCompl N) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R0 (Localization.AtPrime W) B B N).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _)
        (LocalizedModule.equivTensorProduct W.primeCompl N).symm
  unfold muDecompLength
  rw [e1.length_eq, IsLocalRing.length_baseChange, ENat.toNat_mul]
  push_cast
  rfl

private theorem muDecompMud2_symbol_local {R0 B : Type u} [CommRing R0] [CommRing B]
    [IsLocalRing B] (W : Ideal R0) [W.IsPrime] [Algebra R0 B] [Algebra (Localization.AtPrime W) B]
    [IsScalarTower R0 (Localization.AtPrime W) B] [IsLocalHom (algebraMap (Localization.AtPrime W) B)]
    [Module.Flat (Localization.AtPrime W) B] (l : List R0) :
    logSymbol (fun N _ _ => ((Module.length B N).toNat : ℤ)) (l.map (algebraMap R0 B)) B =
      logSymbol (fun N _ _ => muDecompLength W N) l R0 *
        ((Module.length B (B ⧸ (maximalIdeal (Localization.AtPrime W)).map
          (algebraMap (Localization.AtPrime W) B))).toNat : ℤ) := by
  haveI : Module.Flat R0 (Localization.AtPrime W) := IsLocalization.flat _ W.primeCompl
  haveI : Module.Flat R0 B := Module.Flat.trans R0 (Localization.AtPrime W) B
  have key := logSymbol_baseChange (R := R0) (R' := B)
    (fun N _ _ => muDecompLength W N * ((Module.length B (B ⧸ (maximalIdeal
      (Localization.AtPrime W)).map (algebraMap (Localization.AtPrime W) B))).toNat : ℤ))
    (fun N _ _ => ((Module.length B N).toNat : ℤ))
    (fun N N' _ _ _ _ f => by rw [muDecompMud2_length_congr W N N' f])
    (fun N N' _ _ _ _ f => by rw [f.length_eq])
    (fun N _ _ => muDecompMud2_length_tensor_local W N) l R0
  rw [muDecompMud2_symbol_mul] at key
  rw [← key]
  exact muDecompMud2_symbol_congr _ (fun N N' _ _ _ _ f => by rw [f.length_eq]) _ _ _
    (TensorProduct.AlgebraTensorModule.rid R0 B B).symm

private theorem muDecompMud2_symbol_restrict {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (ρ : (M : Type u) → [AddCommGroup M] → [Module R M] → ℤ)
    (ρ' : (M : Type u) → [AddCommGroup M] → [Module S M] → ℤ)
    (hρiso : ∀ (N N' : Type u) [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'],
      (N ≃ₗ[R] N') → ρ N = ρ N')
    (hρ : ∀ (N : Type u) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N],
      ρ N = ρ' N) (l : List R) :
    ∀ (N : Type u) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N],
      logSymbol ρ l N = logSymbol ρ' (l.map (algebraMap R S)) N := by
  induction l with
  | nil => intro N _ _ _ _; exact hρ N
  | cons r l ih =>
    intro N _ _ _ _
    simp only [List.map_cons, logSymbol]
    have hq : ((Ideal.span {algebraMap R S r}) • (⊤ : Submodule S N)).restrictScalars R =
        (Ideal.span {r}) • (⊤ : Submodule R N) := by
      ext x
      simp only [Submodule.restrictScalars_mem, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and, algebraMap_smul]
    have ht : (Submodule.torsionBy S N (algebraMap R S r)).restrictScalars R =
        Submodule.torsionBy R N r := by
      ext x
      simp only [Submodule.restrictScalars_mem, Submodule.mem_torsionBy_iff, algebraMap_smul]
    rw [← ih, ← ih]
    congr 1
    · exact muDecompMud2_symbol_congr ρ hρiso l _ _
        ((Submodule.quotEquivOfEq _ _ hq.symm) ≪≫ₗ Submodule.Quotient.restrictScalarsEquiv R _)
    · exact muDecompMud2_symbol_congr ρ hρiso l _ _
        ((LinearEquiv.ofEq _ _ ht.symm) ≪≫ₗ (Submodule.restrictScalarsEquiv R S N _).restrictScalars R)

private theorem muDecompMud2_cancel (x : WithBot ℕ∞) (k : ℕ) (h1 : x ≤ (k : WithBot ℕ∞))
    (h2 : ((k + 1 : ℕ) : WithBot ℕ∞) ≤ x + 1) : x = (k : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => simp at h2
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      have h1' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((k : ℕ∞) : WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe] at h1'
      simp at h1'
    | coe m =>
      have h1' : m ≤ k := by exact_mod_cast h1
      have h2' : k + 1 ≤ m + 1 := by exact_mod_cast h2
      have : m = k := by omega
      rw [this]
      rfl

private theorem muDecompMud2_card_le_height (hD : IsLogGerm D e p₀ N₀) {J : Finset (Fin s)} {W : Ideal D}
    (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W) : (J.card : ℕ∞) ≤ W.height := by
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  have hWp : W.IsPrime := hW.isPrime
  obtain ⟨n, -, hn, hmin⟩ := hD.equidimensional
  obtain ⟨P, hP, hPW⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal D)) (J := W) bot_le
  have hPp : P.IsPrime := hP.1.1
  have : IsDomain (D ⧸ P) := Ideal.Quotient.isDomain P
  have : IsLocalRing (D ⧸ P) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have hcat : IsCatenaryRing (D ⧸ P) := completeCatenary_isUniversallyCatenaryRing D (D ⧸ P)
  set W' : Ideal (D ⧸ P) := W.map (Ideal.Quotient.mk P) with hW'
  have hW'p : W'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hPW)
  have hF := logBasicMu_height_add_ringKrullDim hcat W'
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPW), hmin P hP] at hF
  have hE := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD J hW
  rw [hn] at hE
  have hle : W'.height ≤ W.height := by
    have h1 := Order.height_le_height_apply_of_strictMono _
      (RingHom.strictMono_comap_of_surjective (Ideal.Quotient.mk_surjective (I := P))) ⟨W', hW'p⟩
    have h2 : PrimeSpectrum.comap (Ideal.Quotient.mk P) ⟨W', hW'p⟩ = ⟨W, hWp⟩ := by
      apply PrimeSpectrum.ext
      rw [PrimeSpectrum.comap_asIdeal]
      show W'.comap _ = W
      rw [hW', Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.mpr hPW]
    rw [h2] at h1
    have e1 := PrimeSpectrum.height_eq_orderHeight (⟨W', hW'p⟩ : PrimeSpectrum (D ⧸ P))
    have e2 := PrimeSpectrum.height_eq_orderHeight (⟨W, hWp⟩ : PrimeSpectrum D)
    rw [← e1, ← e2] at h1
    exact h1
  refine le_trans ?_ hle
  generalize ringKrullDim (D ⧸ W) = d at hF hE
  induction d using WithBot.recBotCoe with
  | bot => simp at hE
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      have h : (⊤ : ℕ∞) + J.card = n := by exact_mod_cast hE
      simp at h
    | coe m =>
      have hE' : m + J.card = n := by exact_mod_cast hE
      generalize W'.height = h at hF
      induction h using ENat.recTopCoe with
      | top =>
        have h : (⊤ : ℕ∞) + m = n := by exact_mod_cast hF
        simp at h
      | coe h =>
        have hF' : h + m = n := by exact_mod_cast hF
        have : h = J.card := by omega
        rw [this]

theorem muDecomp_one_le_mult (hD : IsLogGerm D e p₀ N₀) {J : Finset (Fin s)} {j₀ : Fin s}
    (hj₀ : j₀ ∈ J) {W : Ideal D} (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W) :
    1 ≤ (haveI := hW.isPrime; muDecompMult (muDecompList e J j₀) W) := by
  haveI hWp : W.IsPrime := hW.isPrime
  haveI := hD.isNoetherianRing
  haveI : IsNoetherianRing (logCompletion (Localization.AtPrime W)) :=
    Excellent.completionFacts_isNoetherianRing (Localization.AtPrime W)
  set A := Localization.AtPrime W with hAdef
  set B := logCompletion A with hBdef
  have hsym := muDecompMud2_symbol_local (B := B) W (muDecompList e J j₀)
  suffices h1 : 1 ≤ logSymbol (fun N _ _ => ((Module.length B N).toNat : ℤ))
      ((muDecompList e J j₀).map (algebraMap D B)) B by
    unfold muDecompMult
    rw [hsym] at h1
    by_contra hlt
    push Not at hlt
    exact absurd h1 (not_le.mpr (lt_of_le_of_lt
      (mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)) one_pos))

  have heW : ∀ j ∈ J, e j ∈ W := fun j hj => hW.le (Ideal.subset_span ⟨j, hj, rfl⟩)
  have hmemB : ∀ x ∈ W, algebraMap D B x ∈ maximalIdeal B := fun x hx => by
    have hA : algebraMap D A x ∈ maximalIdeal A := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hx
    rw [IsScalarTower.algebraMap_apply D A B, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_map_iff]
    exact hA
  set a : B := algebraMap D B (e j₀) with hadef
  set L : List D := ((J.erase j₀).sort (· ≤ ·)).map e with hLdef
  have hlist : (muDecompList e J j₀).map (algebraMap D B) = a :: L.map (algebraMap D B) := by
    simp only [muDecompList, List.map_cons, hadef, hLdef]
  rw [hlist]
  simp only [logSymbol]

  have hreg : IsSMulRegular B a := by
    have h0 : IsSMulRegular D (e j₀) :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (logBasicMu_mem_nonZeroDivisors hD j₀)
    haveI : Module.Flat D A := IsLocalization.flat _ W.primeCompl
    haveI : Module.Flat D B := Module.Flat.trans D A B
    exact h0.of_flat
  have htor : Subsingleton (Submodule.torsionBy B B a) := ⟨fun x y => Subtype.ext (hreg
    (((Submodule.mem_torsionBy_iff _ _).mp x.2).trans ((Submodule.mem_torsionBy_iff _ _).mp y.2).symm))⟩
  rw [muDecompMud2_symbol_subsingleton _ (fun N _ _ _ => by simp [Module.length_eq_zero]) _ _ htor,
    sub_zero]

  have ham : a ∈ maximalIdeal B := hmemB _ (heW j₀ hj₀)
  have hne : Ideal.span {a} ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal B).ne_top (top_le_iff.mp (h ▸ Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr ham)))
  haveI : IsLocalRing (B ⧸ Ideal.span {a}) := sepFinite_quotient_isLocalRing _ hne
  haveI : IsNoetherianRing (B ⧸ Ideal.span {a}) := Ideal.Quotient.isNoetherianRing _
  haveI : IsAdicComplete (maximalIdeal (B ⧸ Ideal.span {a})) (B ⧸ Ideal.span {a}) :=
    sepFinite_quotient_isAdicComplete _ hne
  set Bb := B ⧸ Ideal.span {a} with hBbdef
  set π : B →+* Bb := Ideal.Quotient.mk (Ideal.span {a}) with hπdef
  have hπa : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

  set p := ringChar (ResidueField D) with hpdef
  haveI hp : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have hp0 : ((p : ℕ) : Bb) = 0 := by
    have hpD : ((p : ℕ) : D) ∈ Ideal.span {e j₀} := by
      rcases hD.vertical with h | ⟨-, h⟩
      · rw [h]; exact Ideal.zero_mem _
      · exact h j₀
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hpD
    rw [← map_natCast π, ← map_natCast (algebraMap D B), ← hc, map_mul, map_mul, hπa, mul_zero]
  haveI : CharP Bb p := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero hp.out hp0)
  haveI : CharP (ResidueField Bb) p := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero hp.out
    (by rw [← map_natCast (residue Bb), hp0, map_zero]))
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := Bb)

  set L' : List Bb := (L.map (algebraMap D B)).map π with hL'def
  set k := L'.length with hkdef
  set e' : Fin k → Bb := L'.get with he'def
  have hk : k + 1 = J.card := by
    have h1 : k = (J.erase j₀).card := by
      simp only [hkdef, hL'def, hLdef, List.length_map, Finset.length_sort]
    rw [h1, Finset.card_erase_of_mem hj₀]
    have := Finset.card_pos.mpr ⟨j₀, hj₀⟩
    omega
  have hmemL' : ∀ j ∈ J, j ≠ j₀ → π (algebraMap D B (e j)) ∈ L' := by
    intro j hj hj0
    simp only [hL'def, hLdef, List.map_map, List.mem_map, Finset.mem_sort, Finset.mem_erase]
    exact ⟨j, ⟨hj0, hj⟩, rfl⟩
  have he'L : ∀ i, ∃ j ∈ J, e' i = π (algebraMap D B (e j)) := by
    intro i
    have hmem : e' i ∈ L' := List.get_mem _ _
    simp only [hL'def, hLdef, List.map_map, List.mem_map, Finset.mem_sort, Finset.mem_erase] at hmem
    obtain ⟨j, ⟨-, hjJ⟩, hj⟩ := hmem
    exact ⟨j, hjJ, hj.symm⟩
  have hmapm : (maximalIdeal B).map π = maximalIdeal Bb :=
    map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  have he'm : ∀ i, e' i ∈ maximalIdeal Bb := by
    intro i
    obtain ⟨j, hj, hji⟩ := he'L i
    rw [hji, ← hmapm]
    exact Ideal.mem_map_of_mem _ (hmemB _ (heW j hj))

  have hprimeB : ∀ Q : Ideal B, Q.IsPrime → (∀ j ∈ J, algebraMap D B (e j) ∈ Q) →
      Q = maximalIdeal B := by
    intro Q hQ hJQ
    have hq0 : (Q.comap (algebraMap D B)).IsPrime := Ideal.comap_isPrime _ _
    have hspan : Ideal.span (e '' ↑J) ≤ Q.comap (algebraMap D B) :=
      Ideal.span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact hJQ j hj)
    have hq0W : Q.comap (algebraMap D B) ≤ W := by
      intro x hx
      by_contra hxW
      have hu : IsUnit (algebraMap D A x) := IsLocalization.map_units A (⟨x, hxW⟩ : W.primeCompl)
      have hu' : IsUnit (algebraMap D B x) := by
        rw [IsScalarTower.algebraMap_apply D A B]
        exact hu.map _
      exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu')
    have hq0eq : Q.comap (algebraMap D B) = W := le_antisymm hq0W (hW.2 ⟨hq0, hspan⟩ hq0W)
    have hmA0 : maximalIdeal A = W.map (algebraMap D A) :=
      Localization.AtPrime.map_eq_maximalIdeal.symm
    have hmA : maximalIdeal A ≤ Q.comap (algebraMap A B) := by
      intro x hx
      rw [hmA0] at hx
      refine (Ideal.map_le_iff_le_comap.mpr ?_) hx
      intro y hy
      rw [Ideal.mem_comap, Ideal.mem_comap, ← IsScalarTower.algebraMap_apply]
      rw [← hq0eq] at hy
      exact hy
    have hmB0 : maximalIdeal B = (maximalIdeal A).map (algebraMap A B) :=
      AdicCompletion.maximalIdeal_eq_map
    have hmB : maximalIdeal B ≤ Q := by
      intro x hx
      rw [hmB0] at hx
      exact (Ideal.map_le_iff_le_comap.mpr hmA) hx
    exact le_antisymm (le_maximalIdeal hQ.ne_top) hmB
  have hprimeBb : ∀ Q : Ideal Bb, Q.IsPrime → Ideal.span (Set.range e') ≤ Q →
      Q = maximalIdeal Bb := by
    intro Q hQ hle
    have hQB := hprimeB (Q.comap π) (Ideal.comap_isPrime _ _) (fun j hj => by
      rw [Ideal.mem_comap]
      by_cases hj0 : j = j₀
      · subst hj0
        rw [← hadef, hπa]
        exact Q.zero_mem
      · obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hmemL' j hj hj0)
        exact hle (Ideal.subset_span ⟨i, hi⟩))
    rw [← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective Q, hQB, hmapm]
  have hspan_le : Ideal.span (Set.range e') ≤ maximalIdeal Bb :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact he'm i)
  have hrad : (Ideal.span (Set.range e')).radical = maximalIdeal Bb := by
    apply le_antisymm
    · exact (maximalIdeal.isMaximal _).isPrime.radical_le_iff.mpr hspan_le
    · rw [Ideal.radical_eq_sInf]
      exact le_sInf fun Q hQ => (hprimeBb Q hQ.2 hQ.1).ge

  have hdimB : ((J.card : ℕ) : WithBot ℕ∞) ≤ ringKrullDim B := by
    have h1 : ringKrullDim B = ringKrullDim A := Excellent.completionFacts_ringKrullDim A
    have h2 : ringKrullDim A = W.height := IsLocalization.AtPrime.ringKrullDim_eq_height W A
    rw [h1, h2]
    exact_mod_cast muDecompMud2_card_le_height hD hW
  have hdim1 : ringKrullDim B ≤ ringKrullDim Bb + 1 := by
    have h := ringKrullDim_le_ringKrullDim_quotient_add_card ({a} : Finset B) (by
      intro x hx
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      rw [hx, IsLocalRing.ringJacobson_eq_maximalIdeal]
      exact ham)
    rw [Finset.coe_singleton, Finset.card_singleton, Nat.cast_one] at h
    exact h
  have hdim2 : ringKrullDim Bb ≤ (k : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    have hmin : maximalIdeal Bb ∈
        (Ideal.span ((Finset.univ.image e' : Finset Bb) : Set Bb)).minimalPrimes := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact ⟨⟨inferInstance, hspan_le⟩, fun Q hQ _ => (hprimeBb Q hQ.1 hQ.2).ge⟩
    have h := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
    have hc : (Finset.univ.image e').card ≤ k :=
      Finset.card_image_le.trans (by simp)
    have h' : (maximalIdeal Bb).height ≤ (k : ℕ∞) := h.trans (by exact_mod_cast hc)
    exact_mod_cast h'
  have hn : ringKrullDim Bb = (k : WithBot ℕ∞) :=
    muDecompMud2_cancel _ k hdim2 (by rw [hk]; exact hdimB.trans hdim1)

  obtain ⟨Φ, ⟨hΦC, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal Bb) e' he'm
  obtain ⟨hfin, hinj⟩ := cohen_finite_injective ι hι hn e' he'm hrad Φ hΦC hΦX

  set κ := ResidueField Bb with hκdef
  let cc : MvPowerSeries (Fin 0) κ →+* κ := MvPowerSeries.constantCoeff
  have hcc : Function.Bijective cc := by
    refine ⟨fun f g h => ?_, fun x => ⟨MvPowerSeries.C x, by simp [cc]⟩⟩
    ext n
    have hn : n = 0 := Subsingleton.elim _ _
    subst hn
    simpa [cc] using h
  let ψ : MvPowerSeries (Fin k) (MvPowerSeries (Fin 0) κ) →+* Bb :=
    Φ.comp (MvPowerSeries.map cc)
  have hmap_inj : Function.Injective (MvPowerSeries.map (σ := Fin k) cc) := by
    intro f g h
    refine MvPowerSeries.ext fun n => ?_
    apply hcc.1
    have := congrArg (MvPowerSeries.coeff n) h
    simpa [MvPowerSeries.coeff_map] using this
  have hmap_surj : Function.Surjective (MvPowerSeries.map (σ := Fin k) cc) := by
    intro f
    refine ⟨MvPowerSeries.map MvPowerSeries.C f, ?_⟩
    refine MvPowerSeries.ext fun n => ?_
    simp [cc]
  have hψX : ∀ i, ψ (MvPowerSeries.X i) = e' i := by
    intro i
    simp only [ψ, RingHom.comp_apply, MvPowerSeries.map_X, hΦX]
  have hψinj : Function.Injective ψ := hinj.comp hmap_inj
  have hψfin : ψ.Finite := hfin.comp (RingHom.Finite.of_surjective _ hmap_surj)
  have hψC : ∀ r, ψ (MvPowerSeries.C r) = ι (cc r) := by
    intro r
    simp only [ψ, RingHom.comp_apply, MvPowerSeries.map_C]
    exact RingHom.congr_fun hΦC (cc r)

  have hcmp : ∀ (N : Type u) [AddCommGroup N] [Module Bb N] [Module B N] [IsScalarTower B Bb N],
      ((Module.length B N).toNat : ℤ) = logRankVia (ψ.comp MvPowerSeries.C) N := by
    intro N _ _ _ _
    haveI : IsLocalHom (algebraMap B Bb) :=
      Function.Surjective.isLocalHom (algebraMap B Bb) Ideal.Quotient.mk_surjective
    have h1 : Module.length B N = Module.length Bb N := by
      rw [IsLocalRing.length_restrictScalars B Bb N]
      have hs : Function.Surjective (algebraMap (ResidueField B) (ResidueField Bb)) := by
        intro y
        obtain ⟨d, rfl⟩ := residue_surjective y
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective d
        exact ⟨residue B b, by rw [ResidueField.algebraMap_residue]; rfl⟩
      rw [Module.length_eq_of_surjective hs, Module.length_eq_one (ResidueField Bb) (ResidueField Bb),
        mul_one]
    letI : Algebra κ Bb := ι.toAlgebra
    letI : Module κ N := Module.compHom N ι
    haveI : IsScalarTower κ Bb N := ⟨fun c b n => by
      show (ι c * b) • n = ι c • (b • n)
      rw [mul_smul]⟩
    have h2 : Module.length Bb N = Module.length κ N :=
      LocalInvariant.equalRanks_length_eq_length_residueField hι N
    have h3 : (Module.length κ N).toNat = Module.finrank κ N := by
      rw [Module.length_eq_rank, Cardinal.toNat_toENat]
      rfl
    unfold logRankVia
    letI : Module (MvPowerSeries (Fin 0) κ) N := Module.compHom N (ψ.comp MvPowerSeries.C)
    haveI : IsDomain (MvPowerSeries (Fin 0) κ) := NoZeroDivisors.to_isDomain _
    show ((Module.length B N).toNat : ℤ) = (genericRank (MvPowerSeries (Fin 0) κ) N : ℤ)
    rw [finiteAlgebraRank_genericRank_eq_finrank, h1, h2, h3]
    congr 1
    unfold Module.finrank
    rw [rank_eq_of_equiv_equiv cc (AddEquiv.refl N) hcc (fun r n => ?_)]
    show (ψ (MvPowerSeries.C r)) • n = ι (cc r) • n
    rw [hψC]

  have hpos : 1 ≤ (letI := Module.compHom Bb ψ;
      (genericRank (MvPowerSeries (Fin k) (MvPowerSeries (Fin 0) κ)) Bb : ℤ)) := by
    letI := Module.compHom Bb ψ
    haveI : Module.Finite (MvPowerSeries (Fin k) (MvPowerSeries (Fin 0) κ)) Bb := hψfin
    have hne0 : genericRank (MvPowerSeries (Fin k) (MvPowerSeries (Fin 0) κ)) Bb ≠ 0 := by
      intro h0
      obtain ⟨r, hr, hr0⟩ := genericRank_eq_zero_iff.mp h0
      apply hr
      apply hψinj
      rw [map_zero]
      have h1 := hr0 1
      have h2 : r • (1 : Bb) = ψ r := by
        show ψ r • (1 : Bb) = ψ r
        rw [smul_eq_mul, mul_one]
      rw [← h2, h1]
    have := Nat.one_le_iff_ne_zero.mpr hne0
    exact_mod_cast this
  have hisoB : ∀ (N N' : Type u) [AddCommGroup N] [Module B N] [AddCommGroup N'] [Module B N'],
      (N ≃ₗ[B] N') → ((Module.length B N).toNat : ℤ) = ((Module.length B N').toNat : ℤ) :=
    fun N N' _ _ _ _ f => by rw [f.length_eq]
  have hR := muDecompMud2_symbol_restrict (S := Bb) (fun N _ _ => ((Module.length B N).toNat : ℤ))
    (fun N _ _ => logRankVia (ψ.comp MvPowerSeries.C) N) hisoB hcmp (L.map (algebraMap D B)) Bb
  have hL : (L.map (algebraMap D B)).map (algebraMap B Bb) = List.ofFn e' := by
    rw [he'def, List.ofFn_get]
    rfl
  rw [hL] at hR
  have hsymb := logRank_eq_symbol ψ e' hψX Bb hψfin
  have hq : (Ideal.span {a} • (⊤ : Submodule B B)) = (Ideal.span {a} : Submodule B B) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  calc (1 : ℤ) ≤ _ := hpos
    _ = _ := hsymb
    _ = _ := hR.symm
    _ = _ := (muDecompMud2_symbol_congr _ hisoB _ _ _ (Submodule.quotEquivOfEq _ _ hq)).symm

theorem muDecomp_mult_baseChange [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] {J : Finset (Fin s)} (hJ : ∀ j, j ∈ J ↔ e j ∈ y) {j₀ : Fin s} (hj₀ : j₀ ∈ J)
    {W : Ideal D} (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W)
    {W' : Ideal (logCompletion (Localization.AtPrime y))}
    (hW' : (Ideal.span (Set.range fun k : Fin J.card =>
      algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k)))).IsMinimalPrime W')
    (hW'W : W'.comap (algebraMap D (logCompletion (Localization.AtPrime y))) = W) :
    (haveI := hW'.isPrime;
      muDecompMult (muDecompList (fun k : Fin J.card =>
        algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k)))
        Finset.univ ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)) W') =
      (haveI := hW.isPrime; muDecompMult (muDecompList e J j₀) W) *
        (haveI := hW'.isPrime;
          muDecompLength W' (logCompletion (Localization.AtPrime y) ⧸
            W.map (algebraMap D (logCompletion (Localization.AtPrime y))))) := by
  haveI := hW.isPrime
  haveI := hW'.isPrime
  haveI : Module.Flat D (Localization.AtPrime y) := IsLocalization.flat _ y.primeCompl
  haveI : Module.Flat D (logCompletion (Localization.AtPrime y)) :=
    Module.Flat.trans D (Localization.AtPrime y) _
  set C := logCompletion (Localization.AtPrime y)
  set c := muDecompLength W' (C ⧸ W.map (algebraMap D C))
  unfold muDecompMult
  rw [muDecompMud2_list e hj₀]
  have key := logSymbol_baseChange (R := D) (R' := C) (fun N _ _ => muDecompLength W N * c)
    (fun N _ _ => muDecompLength W' N)
    (fun N N' _ _ _ _ f => by rw [muDecompMud2_length_congr W N N' f])
    (fun N N' _ _ _ _ f => muDecompMud2_length_congr W' N N' f)
    (fun N _ _ => muDecompMud2_length_tensor W W' hW'W N) (muDecompList e J j₀) D
  rw [muDecompMud2_symbol_mul] at key
  rw [← key]
  exact muDecompMud2_symbol_congr _ (fun N N' _ _ _ _ f => muDecompMud2_length_congr W' N N' f) _ _ _
    (TensorProduct.AlgebraTensorModule.rid D C C).symm

section LogMuNmud

private theorem muDecompNmud_subMap_finite {D : Type u} [CommRing D] {s : ℕ} {e : Fin s → D}
    {κ : Type u} [Field κ] {n : ℕ} {J : Finset (Fin s)} {j₀ : Fin s} (hj₀ : j₀ ∈ J)
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ →+* D ⧸ Ideal.span {e j₀})
    (hψfin : ψ.Finite)
    (hψX : ∀ k : {k : Fin s // k ≠ j₀}, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k))
    (W : Ideal D) (hW : Ideal.span {e j₀} ≤ W) (hJW : ∀ k ∈ J, e k ∈ W) :
    (muDecompSubMap D e hj₀ ψ W hW).Finite := by
  set U : Finset (Fin s) := Finset.univ.filter (fun k => k ∉ J) with hUdef
  have hjU : j₀ ∉ U := by simp [hUdef, hj₀]
  letI : Module (D ⧸ Ideal.span {e j₀}) (D ⧸ W) := (Ideal.Quotient.factor hW).toModule
  have : Module.Finite (D ⧸ Ideal.span {e j₀}) (D ⧸ W) :=
    RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective hW)
  have hU := logBasicMu_finite ψ hψfin hψX hjU (D ⧸ W) (by
    intro x hx m
    have hxJ : x ∈ J := by simpa [hUdef] using hx
    show Ideal.Quotient.factor hW (Ideal.Quotient.mk _ (e x)) * m = 0
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (hJW x hxJ), zero_mul])
  let σ : Fin n ⊕ {k : Fin s // k ∉ J} ≃ Fin n ⊕ {k // k ∈ U} :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun k => by simp [hUdef])
  letI iU : Module (MvPowerSeries (Fin n ⊕ {k // k ∈ U}) κ) (D ⧸ W) :=
    Module.compHom (D ⧸ W) (logBasicMuRestr ψ hjU)
  have hU' : Module.Finite (MvPowerSeries (Fin n ⊕ {k // k ∈ U}) κ) (D ⧸ W) := hU
  letI : Algebra (MvPowerSeries (Fin n ⊕ {k : Fin s // k ∉ J}) κ)
      (MvPowerSeries (Fin n ⊕ {k // k ∈ U}) κ) := (MvPowerSeries.rename (R := κ) σ).toRingHom.toAlgebra
  letI iJ : Module (MvPowerSeries (Fin n ⊕ {k : Fin s // k ∉ J}) κ) (D ⧸ W) :=
    (muDecompSubMap D e hj₀ ψ W hW).toModule
  have hcompat : ∀ a, muDecompSubMap D e hj₀ ψ W hW a =
      Ideal.Quotient.factor hW (logBasicMuRestr ψ hjU (MvPowerSeries.rename σ a)) := by
    intro a
    simp only [muDecompSubMap, logBasicMuRestr, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPowerSeries.rename_rename]
    rw [muDecompNmud_rename_congr (⇑(logBasicMuEmb (n := n) hjU) ∘ ⇑σ) (muDecompVarEmb (n := n) hj₀)
      (funext fun x => by rcases x with i | k <;> rfl) a]
  have : IsScalarTower (MvPowerSeries (Fin n ⊕ {k : Fin s // k ∉ J}) κ)
      (MvPowerSeries (Fin n ⊕ {k // k ∈ U}) κ) (D ⧸ W) := ⟨fun a b m => by
    show Ideal.Quotient.factor hW (logBasicMuRestr ψ hjU (MvPowerSeries.rename σ a * b)) * m =
      muDecompSubMap D e hj₀ ψ W hW a * (Ideal.Quotient.factor hW (logBasicMuRestr ψ hjU b) * m)
    rw [map_mul, map_mul, hcompat, mul_assoc]⟩
  have : Module.Finite (MvPowerSeries (Fin n ⊕ {k : Fin s // k ∉ J}) κ)
      (MvPowerSeries (Fin n ⊕ {k // k ∈ U}) κ) :=
    Module.Finite.of_surjective (Algebra.linearMap _ _)
      (MvPowerSeries.renameEquiv κ σ).surjective
  exact Module.Finite.trans (MvPowerSeries (Fin n ⊕ {k // k ∈ U}) κ) (D ⧸ W)

theorem muDecomp_injective_of_ringKrullDim {σ κ B : Type*} [Fintype σ] [Field κ] [CommRing B]
    (φ : MvPowerSeries σ κ →+* B) (hφ : φ.Finite)
    (hdim : ringKrullDim B = (Fintype.card σ : WithBot ℕ∞)) : Function.Injective φ := by
  have : IsDomain (MvPowerSeries σ κ) := NoZeroDivisors.to_isDomain _
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have hker : RingHom.ker φ ≠ ⊥ := fun h => ha0 (by
    have : a ∈ RingHom.ker φ := ha
    rw [h] at this
    exact this)
  letI : Algebra (MvPowerSeries σ κ) B := φ.toAlgebra
  have : Module.Finite (MvPowerSeries σ κ) B := hφ
  letI : Algebra (MvPowerSeries σ κ ⧸ RingHom.ker φ) B := (RingHom.kerLift φ).toAlgebra
  have : IsScalarTower (MvPowerSeries σ κ) (MvPowerSeries σ κ ⧸ RingHom.ker φ) B :=
    IsScalarTower.of_algebraMap_eq (fun x => (RingHom.kerLift_mk φ x).symm)
  have : Module.Finite (MvPowerSeries σ κ ⧸ RingHom.ker φ) B :=
    Module.Finite.of_restrictScalars_finite (MvPowerSeries σ κ) _ B
  have h1 := ringKrullDim_eq_of_isIntegral (A := MvPowerSeries σ κ ⧸ RingHom.ker φ) (B := B)
    (RingHom.kerLift_injective φ)
  have hfin : ringKrullDim (MvPowerSeries σ κ) < ⊤ := by
    rw [ringKrullDim_mvPowerSeries]
    exact WithBot.coe_lt_coe.mpr (ENat.coe_lt_top _)
  have h2 := ringKrullDim_quotient_lt (RingHom.ker φ) hker hfin
  rw [h1, hdim, ringKrullDim_mvPowerSeries] at h2
  exact lt_irrefl _ h2

theorem muDecomp_isMinimalPrime_comap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] {I : Ideal R} {W' : Ideal S}
    (hW' : (I.map (algebraMap R S)).IsMinimalPrime W') :
    I.IsMinimalPrime (W'.comap (algebraMap R S)) := by
  have := hW'.isPrime
  refine ⟨⟨Ideal.comap_isPrime _ _, Ideal.map_le_iff_le_comap.mp hW'.le⟩, fun Q hQ hQW => ?_⟩
  have := hQ.1
  by_contra hne
  have hlt : Q < W'.comap (algebraMap R S) := lt_of_le_of_ne hQW (fun h => hne (h ▸ le_rfl))
  obtain ⟨P, hPW, hP, hlies⟩ :=
    Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (R := R) (S := S) W' hlt
  have hPQ : P.comap (algebraMap R S) = Q := hlies.over.symm
  have hIP : I.map (algebraMap R S) ≤ P := by
    rw [Ideal.map_le_iff_le_comap, hPQ]
    exact hQ.2
  have hWP : W' ≤ P := hW'.2 ⟨hP, hIP⟩ hPW
  exact hne (hPQ ▸ Ideal.comap_mono hWP)

end LogMuNmud

section LogMuNmud2

variable {R : Type u} [CommRing R] [IsLocalRing R] {s : ℕ} {e : Fin s → R}

private def muDecompNmud_sr {κ : Type u} [Field κ] {n : ℕ} {J : Finset (Fin s)} {j₀ : Fin s}
    (hj₀ : j₀ ∈ J) (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ →+* R ⧸ Ideal.span {e j₀})
    (W : Ideal R) : ℤ :=
  if h : Ideal.span {e j₀} ≤ W then (muDecompSubRank R e hj₀ ψ W h : ℤ) else 0

private theorem muDecompNmud_dim_cancel {a : WithBot ℕ∞} {n s : ℕ}
    (h : a + (s : WithBot ℕ∞) = ((n + s : ℕ) : WithBot ℕ∞)) : a = (n : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot =>
    exfalso
    have h2 : ((n + s : ℕ) : WithBot ℕ∞) = ((((n + s : ℕ) : ℕ∞)) : WithBot ℕ∞) := rfl
    rw [WithBot.bot_add, h2] at h
    exact WithBot.bot_ne_coe h
  | coe a =>
    have h' : a + (s : ℕ∞) = ((n + s : ℕ) : ℕ∞) := by exact_mod_cast h
    have h'' : a + (s : ℕ∞) = (n : ℕ∞) + (s : ℕ∞) := by rw [h']; push_cast; rfl
    have := WithTop.add_right_cancel (ENat.coe_ne_top s) h''
    rw [this]
    rfl

private theorem muDecompNmud_fibre {p₀ N₀ : ℕ} (hR : IsLogGerm R e p₀ N₀) {j₀ : Fin s}
    {κ : Type u} [Field κ] {n : ℕ}
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ →+* R ⧸ Ideal.span {e j₀})
    (hdim : ringKrullDim R = ((n + s : ℕ) : WithBot ℕ∞)) (hψfin : ψ.Finite)
    (hψX : ∀ k : {k : Fin s // k ≠ j₀}, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k))
    (K : Ideal R) (hK : Ideal.span (e '' ↑(Finset.univ : Finset (Fin s))) ≤ K)
    (hKj : Ideal.span {e j₀} ≤ K)
    (hfin : (Ideal.span (e '' ↑(Finset.univ : Finset (Fin s)))).minimalPrimes.Finite) :
    (letI := (muDecompSubMap R e (Finset.mem_univ j₀) ψ K hKj).toModule;
      (genericRank (MvPowerSeries (Fin n ⊕ {k : Fin s // k ∉ (Finset.univ : Finset (Fin s))}) κ)
        (R ⧸ K) : ℤ)) =
      ∑ W' ∈ hfin.toFinset.filter (K ≤ ·),
        muDecompNmud_len W' (R ⧸ K) * muDecompNmud_sr (Finset.mem_univ j₀) ψ W' := by
  have : IsNoetherianRing R := hR.isNoetherianRing
  set V₀ := MvPowerSeries (Fin n ⊕ {k : Fin s // k ∉ (Finset.univ : Finset (Fin s))}) κ
  have : IsDomain V₀ := NoZeroDivisors.to_isDomain _
  set I' := Ideal.span (e '' ↑(Finset.univ : Finset (Fin s))) with hI'
  have hI'j : Ideal.span {e j₀} ≤ I' :=
    Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem e
      (Finset.mem_coe.2 (Finset.mem_univ j₀))))
  have hmemI' : ∀ k, e k ∈ I' := fun k =>
    Ideal.subset_span (Set.mem_image_of_mem e (Finset.mem_coe.2 (Finset.mem_univ k)))
  set φ' := muDecompSubMap R e (Finset.mem_univ j₀) ψ I' hI'j with hφ'def
  set φK := muDecompSubMap R e (Finset.mem_univ j₀) ψ K hKj with hφKdef
  have hφ' : φ'.Finite := muDecompNmud_subMap_finite (Finset.mem_univ j₀) ψ hψfin hψX I' hI'j
    (fun k _ => hmemI' k)
  have hφK : φK.Finite := muDecompNmud_subMap_finite (Finset.mem_univ j₀) ψ hψfin hψX K hKj
    (fun k _ => hK (hmemI' k))
  have hsub : ∀ (L L' : Ideal R) (hL : Ideal.span {e j₀} ≤ L) (hLL' : L ≤ L'),
      (Ideal.Quotient.factor hLL').comp (muDecompSubMap R e (Finset.mem_univ j₀) ψ L hL) =
        muDecompSubMap R e (Finset.mem_univ j₀) ψ L' (hL.trans hLL') := by
    intro L L' hL hLL'
    refine RingHom.ext fun a => ?_
    simp only [muDecompSubMap, RingHom.comp_apply, Ideal.Quotient.factor_comp_apply]
  letI : Module V₀ (R ⧸ K) := φK.toModule
  have hI : ∀ x : R ⧸ K, ∀ i ∈ K, i • x = 0 := fun x i hi => by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hi,
      zero_mul]
  have hC : ∀ (a : V₀) (r : R), Ideal.Quotient.mk K r = φK a → ∀ x : R ⧸ K, a • x = r • x := by
    intro a r hr x
    show φK a * x = r • x
    rw [← hr, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  have G := (muDecompNmud_gen_main φK hφK (N := R ⧸ K) inferInstance hI).2 hC
  rw [G]
  have hset : (muDecompNmud_gen_finite φK hφK).toFinset = hfin.toFinset.filter (K ≤ ·) := by
    ext W'
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hWp, hKW, hW0⟩
      refine ⟨⟨⟨hWp, hK.trans hKW⟩, fun Q hQ hQW => ?_⟩, hKW⟩
      have := hQ.1
      have h0' : (W'.map (Ideal.Quotient.mk I')).comap φ' = ⊥ := by
        rw [eq_bot_iff]
        intro a ha
        rw [← hW0]
        rw [Ideal.mem_comap] at ha ⊢
        have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.factor (hK)) ha
        rw [Ideal.map_map, Ideal.Quotient.factor_comp_mk] at h1
        have h2 : Ideal.Quotient.factor hK (φ' a) = φK a := by
          rw [← RingHom.comp_apply, hsub I' K hI'j hK]
        rwa [h2] at h1
      exact (muDecompNmud_gen_eq_of_le φ' hφ' hQ.2 h0' hQW).ge
    · rintro ⟨hmin, hKW⟩
      have := hmin.isPrime
      refine ⟨hmin.isPrime, hKW, ?_⟩
      have hdimW : ringKrullDim (R ⧸ W') = (n : WithBot ℕ∞) := by
        have := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hR Finset.univ hmin
        rw [hdim, Finset.card_univ, Fintype.card_fin] at this
        exact muDecompNmud_dim_cancel this
      have hinj := muDecomp_injective_of_ringKrullDim
        ((Ideal.Quotient.factor hKW).comp φK)
        (by rw [hsub K W' hKj hKW]
            exact muDecompNmud_subMap_finite (Finset.mem_univ j₀) ψ hψfin hψX W' (hKj.trans hKW)
              (fun k _ => hKW (hK (hmemI' k))))
        (by rw [hdimW]; simp)
      rw [eq_bot_iff]
      intro a ha
      rw [Ideal.mem_comap] at ha
      rw [Ideal.mem_bot]
      apply hinj
      rw [map_zero, RingHom.comp_apply]
      obtain ⟨w, hw, hwa⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp ha
      rw [← hwa, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hw
  rw [hset]
  refine Finset.sum_congr rfl fun W' hW' => ?_
  rw [Finset.mem_filter] at hW'
  congr 1
  simp only [muDecompNmud_rW, dif_pos hW'.2, muDecompNmud_sr, dif_pos (hKj.trans hW'.2)]
  unfold muDecompSubRank
  rw [hsub K W' hKj hW'.2]

theorem muDecomp_genericRank_eq_finsum_fibre {p₀ N₀ : ℕ} (hR : IsLogGerm R e p₀ N₀) {j₀ : Fin s}
    {κ : Type u} [Field κ] {n : ℕ}
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ →+* R ⧸ Ideal.span {e j₀})
    (hdim : ringKrullDim R = ((n + s : ℕ) : WithBot ℕ∞)) (hψfin : ψ.Finite)
    (hψX : ∀ k : {k : Fin s // k ≠ j₀}, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k))
    (K : Ideal R) (hK : Ideal.span (e '' ↑(Finset.univ : Finset (Fin s))) ≤ K)
    (hKj : Ideal.span {e j₀} ≤ K) :
    (letI := (muDecompSubMap R e (Finset.mem_univ j₀) ψ K hKj).toModule;
      (genericRank (MvPowerSeries (Fin n ⊕ {k : Fin s // k ∉ (Finset.univ : Finset (Fin s))}) κ)
        (R ⧸ K) : ℤ)) =
      ∑ᶠ (W' : Ideal R)
        (hW' : (Ideal.span (e '' ↑(Finset.univ : Finset (Fin s)))).IsMinimalPrime W' ∧ K ≤ W'),
        (haveI := hW'.1.isPrime; muDecompLength W' (R ⧸ K)) *
          (muDecompSubRank R e (Finset.mem_univ j₀) ψ W'
            (muDecomp_span_le R e (Finset.mem_univ j₀) hW'.1) : ℤ) := by
  have : IsNoetherianRing R := hR.isNoetherianRing
  have hfin : (Ideal.span (e '' ↑(Finset.univ : Finset (Fin s)))).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing R _
  rw [muDecompNmud_fibre hR ψ hdim hψfin hψX K hK hKj hfin]
  have hfinT : {W' : Ideal R |
      (Ideal.span (e '' ↑(Finset.univ : Finset (Fin s)))).IsMinimalPrime W' ∧ K ≤ W'}.Finite :=
    hfin.subset fun W' hW' => hW'.1
  have hT : hfin.toFinset.filter (K ≤ ·) = hfinT.toFinset := by
    ext W'
    simp [Set.Finite.mem_toFinset]
  rw [hT, ← finsum_mem_eq_finite_toFinset_sum _ hfinT]
  refine finsum_congr fun W' => finsum_congr fun hW' => ?_
  have := hW'.1.isPrime
  rw [muDecompNmud_len_eq, muDecompNmud_sr, dif_pos (muDecomp_span_le R e (Finset.mem_univ j₀) hW'.1)]
  rfl

end LogMuNmud2

section LogMuNmud3

open IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {s : ℕ} {e : Fin s → R}

private theorem muDecompNmud_mu_eq_rank [IsNoetherianRing R] {j₀ : Fin s} {κ : Type u} [Field κ]
    {n : ℕ} (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ →+* R ⧸ Ideal.span {e j₀})
    (hψfin : ψ.Finite)
    (hψC : ∀ y : R ⧸ Ideal.span {e j₀}, ∃! c : κ,
      y - ψ (MvPowerSeries.C c) ∈ (maximalIdeal R).map (Ideal.Quotient.mk _))
    (hψX : ∀ k : {k : Fin s // k ≠ j₀}, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k))
    (hred : ∃ t : Fin n → R, (∀ i, Ideal.Quotient.mk _ (t i) = ψ (MvPowerSeries.X (Sum.inl i))) ∧
      ∃ M : ℕ, (maximalIdeal R).map (logStratumMk R e) ^ (M + 1) =
        Ideal.span (Set.range fun i => logStratumMk R e (t i)) *
          (maximalIdeal R).map (logStratumMk R e) ^ M)
    (K : Ideal R) (hK : Ideal.span (e '' ↑(Finset.univ : Finset (Fin s))) ≤ K)
    (hKj : Ideal.span {e j₀} ≤ K) [IsLocalRing (R ⧸ K)] (hQred : IsReduced (R ⧸ K))
    (hinj : Function.Injective (muDecompSubMap R e (Finset.mem_univ j₀) ψ K hKj)) :
    ClassDD.mu (R ⧸ K) = (letI := (muDecompSubMap R e (Finset.mem_univ j₀) ψ K hKj).toModule;
      genericRank (MvPowerSeries (Fin n ⊕ {k : Fin s // k ∉ (Finset.univ : Finset (Fin s))}) κ)
        (R ⧸ K)) := by
  set Q := R ⧸ K
  set V₀ := MvPowerSeries (Fin n ⊕ {k : Fin s // k ∉ (Finset.univ : Finset (Fin s))}) κ
  have : IsDomain V₀ := NoZeroDivisors.to_isDomain _
  have : IsNoetherianRing Q := Ideal.Quotient.isNoetherianRing _
  set φK := muDecompSubMap R e (Finset.mem_univ j₀) ψ K hKj with hφKdef
  have hmemI' : ∀ k, e k ∈ Ideal.span (e '' ↑(Finset.univ : Finset (Fin s))) := fun k =>
    Ideal.subset_span (Set.mem_image_of_mem e (Finset.mem_coe.2 (Finset.mem_univ k)))
  have hφK : φK.Finite := muDecompNmud_subMap_finite (Finset.mem_univ j₀) ψ hψfin hψX K hKj
    (fun k _ => hK (hmemI' k))
  have hφKC : ∀ c : κ, φK (MvPowerSeries.C c) = Ideal.Quotient.factor hKj (ψ (MvPowerSeries.C c)) := by
    intro c
    simp only [hφKdef, muDecompSubMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPowerSeries.rename_C]
  have hφKX : ∀ i, φK (MvPowerSeries.X (Sum.inl i)) =
      Ideal.Quotient.factor hKj (ψ (MvPowerSeries.X (Sum.inl i))) := by
    intro i
    simp only [hφKdef, muDecompSubMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPowerSeries.rename_X]
    rfl
  have hmaxQ : (maximalIdeal R).map (Ideal.Quotient.mk K) = maximalIdeal Q :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  let θ₀ : κ →+* ResidueField Q := (residue Q).comp (φK.comp MvPowerSeries.C)
  have hθsurj : Function.Surjective θ₀ := by
    intro z
    obtain ⟨q, rfl⟩ := residue_surjective z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨c, hc, -⟩ := hψC (Ideal.Quotient.mk _ r)
    refine ⟨c, ?_⟩
    show residue Q (φK (MvPowerSeries.C c)) = residue Q (Ideal.Quotient.mk K r)
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, hφKC, ← Ideal.Quotient.factor_mk hKj r,
      ← map_sub, ← neg_sub, map_neg, neg_mem_iff, ← hmaxQ]
    have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.factor hKj) hc
    rwa [Ideal.map_map, Ideal.Quotient.factor_comp_mk] at h1
  let θ : κ ≃+* ResidueField Q := RingEquiv.ofBijective θ₀ ⟨θ₀.injective, hθsurj⟩
  have : IsEmpty {k : Fin s // k ∉ (Finset.univ : Finset (Fin s))} :=
    ⟨fun k => k.2 (Finset.mem_univ _)⟩
  let τ : Fin n ≃ Fin n ⊕ {k : Fin s // k ∉ (Finset.univ : Finset (Fin s))} :=
    (Equiv.sumEmpty _ _).symm
  let mθ : MvPowerSeries (Fin n) (ResidueField Q) →+* MvPowerSeries (Fin n) κ :=
    MvPowerSeries.map (θ.symm : ResidueField Q →+* κ)
  have hmθ : Function.Bijective mθ := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨MvPowerSeries.map (θ : κ →+* ResidueField Q), fun x => ?_, fun x => ?_⟩ <;>
    · ext d
      simp [mθ]
  let B : MvPowerSeries (Fin n) (ResidueField Q) →+* V₀ :=
    (MvPowerSeries.rename (R := κ) ⇑τ).toRingHom.comp mθ
  have hB : Function.Bijective B := by
    have h := (MvPowerSeries.renameEquiv κ τ).bijective
    exact h.comp hmθ
  let Φ : MvPowerSeries (Fin n) (ResidueField Q) →+* Q := φK.comp B
  have hΦinj : Function.Injective Φ := hinj.comp hB.1
  have hΦfin : Φ.Finite := hφK.comp (RingHom.Finite.of_surjective B hB.2)
  have hΦC : ∀ z, residue Q (Φ (MvPowerSeries.C z)) = z := by
    intro z
    show residue Q (φK (MvPowerSeries.rename (R := κ) ⇑τ
      (MvPowerSeries.map (θ.symm : ResidueField Q →+* κ) (MvPowerSeries.C z)))) = z
    rw [MvPowerSeries.map_C, MvPowerSeries.rename_C]
    exact θ.apply_symm_apply z
  have hΦproj : IsProjection Q Φ :=
    { injective := hΦinj
      isLocalHom := RingHom.IsIntegral.isLocalHom hΦfin.to_isIntegral hΦinj
      residue_apply_C := hΦC
      finite := hΦfin }
  obtain ⟨t, ht, M, hM⟩ := hred
  have hΦX : ∀ i, Φ (MvPowerSeries.X i) = Ideal.Quotient.mk K (t i) := by
    intro i
    show φK (MvPowerSeries.rename (R := κ) ⇑τ
      (MvPowerSeries.map (θ.symm : ResidueField Q →+* κ) (MvPowerSeries.X i))) = _
    rw [MvPowerSeries.map_X, MvPowerSeries.rename_X]
    show φK (MvPowerSeries.X (Sum.inl i)) = _
    rw [hφKX, ← ht, Ideal.Quotient.factor_mk]
  have hspan : Ideal.span (e '' ↑(Finset.univ : Finset (Fin s))) = Ideal.span (Set.range e) := by
    rw [Finset.coe_univ, Set.image_univ]
  have hradK : (Ideal.span (Set.range e)).radical ≤ K := by
    intro x hx
    obtain ⟨k, hk⟩ := hx
    have h1 : x ^ k ∈ K := hK (hspan ▸ hk)
    have h2 : (Ideal.Quotient.mk K x) ^ k = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ ⟨k, h2⟩)
  let g : logStratum R e →+* Q := Ideal.Quotient.factor hradK
  have hgcomp : g.comp (logStratumMk R e) = Ideal.Quotient.mk K := Ideal.Quotient.factor_comp_mk hradK
  have hmapmax : ((maximalIdeal R).map (logStratumMk R e)).map g = maximalIdeal Q := by
    rw [Ideal.map_map, hgcomp, hmaxQ]
  have hmapt : (Ideal.span (Set.range fun i => logStratumMk R e (t i))).map g =
      projectionIdeal Q Φ := by
    rw [Ideal.map_span, ← Set.range_comp]
    unfold projectionIdeal
    congr 1
    ext x
    simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [hΦX]; exact (Ideal.Quotient.factor_mk hradK (t i)).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [hΦX]; exact Ideal.Quotient.factor_mk hradK (t i)⟩
  have hred' := congrArg (Ideal.map g) hM
  rw [Ideal.map_pow, Ideal.map_mul, Ideal.map_pow, hmapmax, hmapt] at hred'
  have hΦred : IsReductionProjection Q Φ := ⟨hΦproj, M, hred'⟩
  have hmu_le : ClassDD.mu Q ≤ projectionRank Q Φ := ClassDD.mu_le hΦproj
  have hne : {r : ℕ | ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (ResidueField Q) →+* Q),
      IsProjection Q φ ∧ projectionRank Q φ = r}.Nonempty := ⟨_, n, Φ, hΦproj, rfl⟩
  obtain ⟨m, φ₁, hφ₁, hr₁⟩ := Nat.sInf_mem hne
  have hge : projectionRank Q Φ ≤ ClassDD.mu Q :=
    (LocalInvariant.equalRanks_projectionRank_le hΦred hφ₁).trans (le_of_eq hr₁)
  rw [le_antisymm hmu_le hge]
  unfold projectionRank
  letI := Φ.toModule
  letI := φK.toModule
  exact logBasicMu_genericRank_congr B hB (AddEquiv.refl _) (fun a m => rfl)

end LogMuNmud3

section LogMuNmud4

open IsLocalRing

private theorem muDecompNmud_subMap_injective {R : Type u} [CommRing R] [IsLocalRing R] {s : ℕ}
    {e : Fin s → R} {p₀ N₀ : ℕ} (hR : IsLogGerm R e p₀ N₀) {j₀ : Fin s} {κ : Type u} [Field κ]
    {n : ℕ} (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ →+* R ⧸ Ideal.span {e j₀})
    (hdim : ringKrullDim R = ((n + s : ℕ) : WithBot ℕ∞)) (hψfin : ψ.Finite)
    (hψX : ∀ k : {k : Fin s // k ≠ j₀}, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k))
    {W' : Ideal R} (hW' : (Ideal.span (e '' ↑(Finset.univ : Finset (Fin s)))).IsMinimalPrime W')
    (hW'j : Ideal.span {e j₀} ≤ W') :
    Function.Injective (muDecompSubMap R e (Finset.mem_univ j₀) ψ W' hW'j) := by
  have hdimW : ringKrullDim (R ⧸ W') = (n : WithBot ℕ∞) := by
    have := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hR Finset.univ hW'
    rw [hdim, Finset.card_univ, Fintype.card_fin] at this
    exact muDecompNmud_dim_cancel this
  refine muDecomp_injective_of_ringKrullDim _
    (muDecompNmud_subMap_finite (Finset.mem_univ j₀) ψ hψfin hψX W' hW'j (fun k _ => hW'.le
      (Ideal.subset_span (Set.mem_image_of_mem e (Finset.mem_coe.2 (Finset.mem_univ k)))))) ?_
  rw [hdimW]
  simp

theorem muDecomp_comap_eq_of_isMinimalPrime {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] {I W : Ideal R} (hW : I.IsMinimalPrime W) {W' : Ideal S}
    (hW' : (I.map (algebraMap R S)).IsMinimalPrime W') (hle : W ≤ W'.comap (algebraMap R S)) :
    W'.comap (algebraMap R S) = W := by
  have h := muDecomp_isMinimalPrime_comap hW'
  exact le_antisymm (h.2 hW.1 hle) hle

theorem muDecomp_isMinimalPrime_of_map {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] {I W : Ideal R} (hW : I.IsMinimalPrime W) {W' : Ideal S}
    (hW' : W' ∈ (W.map (algebraMap R S)).minimalPrimes) :
    (I.map (algebraMap R S)).IsMinimalPrime W' ∧ W'.comap (algebraMap R S) = W := by
  have hWp := hW.isPrime
  have hW'p : W'.IsPrime := hW'.1.1
  have hle : W ≤ W'.comap (algebraMap R S) := Ideal.map_le_iff_le_comap.mp hW'.1.2
  have hc : W'.comap (algebraMap R S) = W := by
    by_contra hne
    have hlt : W < W'.comap (algebraMap R S) := lt_of_le_of_ne hle (Ne.symm hne)
    obtain ⟨P, hPW, hP, hlies⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (R := R) (S := S) W' hlt
    have hPc : P.comap (algebraMap R S) = W := hlies.over.symm
    have hWP : W.map (algebraMap R S) ≤ P := by
      rw [Ideal.map_le_iff_le_comap, hPc]
    have := hW'.2 ⟨hP, hWP⟩ hPW
    exact hne (le_antisymm (hPc ▸ Ideal.comap_mono this) hle)
  refine ⟨⟨⟨hW'p, (Ideal.map_mono hW.le).trans hW'.1.2⟩, fun Q hQ hQW => ?_⟩, hc⟩
  have := hQ.1
  have hQc : I ≤ Q.comap (algebraMap R S) := Ideal.map_le_iff_le_comap.mp hQ.2
  have hQW' : Q.comap (algebraMap R S) ≤ W := hc ▸ Ideal.comap_mono hQW
  have hWQ : W ≤ Q.comap (algebraMap R S) := hW.2 ⟨Ideal.comap_isPrime _ _, hQc⟩ hQW'
  exact hW'.2 ⟨this, Ideal.map_le_iff_le_comap.mpr hWQ⟩ hQW

private theorem muDecompNmud_mult_eq {R : Type u} [CommRing R] (L : List R) (W : Ideal R)
    [W.IsPrime] :
    muDecompMult L W = logSymbol (fun N _ _ => muDecompNmud_len W N) L R := by
  unfold muDecompMult
  congr 1
  funext N _ _
  rw [muDecompNmud_len_eq]
  rfl

end LogMuNmud4

theorem muDecomp_logMu_completion [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] {J : Finset (Fin s)} (hJ : ∀ j, j ∈ J ↔ e j ∈ y) {j₀ : Fin s} (hj₀ : j₀ ∈ J)
    (hDy : IsLogGerm (logCompletion (Localization.AtPrime y)) (fun k : Fin J.card =>
      algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) p₀ N₀) :
    (logMu (logCompletion (Localization.AtPrime y)) (fun k : Fin J.card =>
      algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) : ℤ) =
      ∑ᶠ (W : Ideal D) (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W ∧ W ≤ y),
        (haveI := hW.1.isPrime; muDecompMult (muDecompList e J j₀) W) *
          (muDecompLocalMu D y W hW.2 : ℤ) := by
  classical
  have hNO : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  have hNDh : IsNoetherianRing (logCompletion (Localization.AtPrime y)) := hDy.isNoetherianRing
  have : Module.Flat D (Localization.AtPrime y) := inferInstance
  have : Module.Flat (Localization.AtPrime y) (logCompletion (Localization.AtPrime y)) :=
    inferInstance
  have : Module.Flat D (logCompletion (Localization.AtPrime y)) :=
    Module.Flat.trans D (Localization.AtPrime y) (logCompletion (Localization.AtPrime y))
  have : Algebra.HasGoingDown D (logCompletion (Localization.AtPrime y)) := inferInstance
  have hemb : J.orderEmbOfFin rfl ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩) = j₀ := by
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have hspan' : Ideal.span ((fun k : Fin J.card =>
      algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) ''
        ↑(Finset.univ : Finset (Fin J.card))) =
      (Ideal.span (e '' ↑J)).map (algebraMap D (logCompletion (Localization.AtPrime y))) := by
    rw [Ideal.map_span, Finset.coe_univ, Set.image_univ]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨e (J.orderEmbOfFin rfl k), ⟨_, Finset.orderEmbOfFin_mem J rfl k, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ : j ∈ Set.range (J.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hj
      exact ⟨k, by rw [hk]⟩
  have hcomapmax : (maximalIdeal (logCompletion (Localization.AtPrime y))).comap
      (algebraMap D (logCompletion (Localization.AtPrime y))) = y := by
    have h1 := (LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime y)).comap_pow 1
    rw [pow_one, pow_one] at h1
    rw [IsScalarTower.algebraMap_eq D (Localization.AtPrime y) (logCompletion (Localization.AtPrime y)),
      ← Ideal.comap_comap, h1]
    exact Localization.AtPrime.under_maximalIdeal ..

  have hs' : J.card ≠ 0 := Finset.card_ne_zero.mpr ⟨j₀, hj₀⟩
  obtain ⟨r, hr⟩ := muDecomp_ranksAt_nonempty hDy ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)
  have hmem : r ∈ logMuRanks (logCompletion (Localization.AtPrime y)) (fun k : Fin J.card =>
      algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) :=
    ⟨_, hr⟩
  have hlogMu : logMu (logCompletion (Localization.AtPrime y)) (fun k : Fin J.card =>
      algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) = r := by
    unfold logMu
    rw [if_neg hs']
    exact logBasicMu_eq_of_mem hDy (Nat.sInf_mem ⟨r, hmem⟩) hmem
  obtain ⟨κ', _, n', ψ', hdim, -, hfin, hcoef, -, hinr, hred, rfl⟩ := hr

  have h2 := muDecomp_rank_eq hDy (J := Finset.univ)
    (j₀ := (J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩) (Finset.mem_univ _) ψ' hfin hinr
  rw [hlogMu, h2]

  have hfin' : (Ideal.span ((fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) '' ↑(Finset.univ : Finset (Fin J.card)))).minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  have hfinI : (Ideal.span (e '' ↑J)).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing D _
  have hL : (∑ᶠ (W' : Ideal (logCompletion (Localization.AtPrime y))) (hW' : (Ideal.span ((fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) '' ↑(Finset.univ : Finset (Fin J.card)))).IsMinimalPrime W'),
      (haveI := hW'.isPrime; muDecompMult (muDecompList (fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) Finset.univ ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)) W') *
        (muDecompSubRank (logCompletion (Localization.AtPrime y)) (fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) (Finset.mem_univ ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)) ψ' W'
          (muDecomp_span_le (logCompletion (Localization.AtPrime y)) (fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) (Finset.mem_univ ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)) hW') : ℤ)) =
      ∑ W' ∈ hfin'.toFinset, logSymbol (fun N _ _ => muDecompNmud_len W' N)
        (muDecompList (fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) Finset.univ ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)) (logCompletion (Localization.AtPrime y)) *
        muDecompNmud_sr (e := (fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k)))) (Finset.mem_univ ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)) ψ' W' := by
    rw [← finsum_mem_eq_finite_toFinset_sum _ hfin']
    refine finsum_congr fun W' => finsum_congr fun hW' => ?_
    have := hW'.isPrime
    rw [muDecompNmud_mult_eq, muDecompNmud_sr,
      dif_pos (muDecomp_span_le (logCompletion (Localization.AtPrime y)) (fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) (Finset.mem_univ ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)) hW')]
  have hfinT : {W : Ideal D | (Ideal.span (e '' ↑J)).IsMinimalPrime W ∧ W ≤ y}.Finite :=
    hfinI.subset fun W hW => hW.1
  have hR : (∑ᶠ (W : Ideal D) (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W ∧ W ≤ y),
      (haveI := hW.1.isPrime; muDecompMult (muDecompList e J j₀) W) *
        (muDecompLocalMu D y W hW.2 : ℤ)) =
      ∑ W ∈ hfinT.toFinset, logSymbol (fun N _ _ => muDecompNmud_len W N) (muDecompList e J j₀) D *
        (if h : W ≤ y then (muDecompLocalMu D y W h : ℤ) else 0) := by
    rw [← finsum_mem_eq_finite_toFinset_sum _ hfinT]
    refine finsum_congr fun W => finsum_congr fun hW => ?_
    have := hW.1.isPrime
    rw [dif_pos hW.2, muDecompNmud_mult_eq]
  rw [hL, hR]
  have hmaps : ∀ W' ∈ hfin'.toFinset, W'.comap (algebraMap D (logCompletion (Localization.AtPrime y))) ∈ hfinT.toFinset := by
    intro W' hW'
    rw [Set.Finite.mem_toFinset] at hW'
    rw [Set.Finite.mem_toFinset]
    have hW'' : ((Ideal.span (e '' ↑J)).map (algebraMap D (logCompletion (Localization.AtPrime y)))).IsMinimalPrime W' := hspan' ▸ hW'
    have := hW'.isPrime
    refine ⟨muDecomp_isMinimalPrime_comap hW'', ?_⟩
    exact (Ideal.comap_mono (le_maximalIdeal hW'.isPrime.ne_top)).trans hcomapmax.le
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [Set.Finite.mem_toFinset] at hW
  obtain ⟨hWmin, hWy⟩ := hW
  have hWp := hWmin.isPrime
  rw [dif_pos hWy]
  have hterm : ∀ W' ∈ hfin'.toFinset.filter (fun W' => W'.comap (algebraMap D (logCompletion (Localization.AtPrime y))) = W),
      logSymbol (fun N _ _ => muDecompNmud_len W' N) (muDecompList (fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) Finset.univ ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)) (logCompletion (Localization.AtPrime y)) *
        muDecompNmud_sr (e := (fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k)))) (Finset.mem_univ ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)) ψ' W' =
      logSymbol (fun N _ _ => muDecompNmud_len W N) (muDecompList e J j₀) D *
        (muDecompNmud_len W' ((logCompletion (Localization.AtPrime y)) ⧸ W.map (algebraMap D (logCompletion (Localization.AtPrime y)))) *
          muDecompNmud_sr (e := (fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k)))) (Finset.mem_univ ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)) ψ' W') := by
    intro W' hW'
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hW'
    obtain ⟨hW'min, hW'c⟩ := hW'
    have := hW'min.isPrime
    have hW'r : (Ideal.span (Set.range (fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))))).IsMinimalPrime W' := by
      rwa [Finset.coe_univ, Set.image_univ] at hW'min
    have hbc := muDecomp_mult_baseChange hD y hJ hj₀ hWmin hW'r hW'c
    rw [← mul_assoc, ← muDecompNmud_mult_eq, ← muDecompNmud_mult_eq, hbc, muDecompNmud_len_eq]
    rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hK : (Ideal.span ((fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) '' ↑(Finset.univ : Finset (Fin J.card)))) ≤ W.map (algebraMap D (logCompletion (Localization.AtPrime y))) := by
    rw [hspan']
    exact Ideal.map_mono hWmin.le
  have hKj : Ideal.span {(fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)} ≤ W.map (algebraMap D (logCompletion (Localization.AtPrime y))) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show (algebraMap D (logCompletion (Localization.AtPrime y))) (e (J.orderEmbOfFin rfl ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩))) ∈ W.map (algebraMap D (logCompletion (Localization.AtPrime y)))
    rw [hemb]
    exact Ideal.mem_map_of_mem _ (hWmin.le (Ideal.subset_span (Set.mem_image_of_mem e hj₀)))
  have hfilter : hfin'.toFinset.filter (fun W' => W'.comap (algebraMap D (logCompletion (Localization.AtPrime y))) = W) =
      hfin'.toFinset.filter (W.map (algebraMap D (logCompletion (Localization.AtPrime y))) ≤ ·) := by
    ext W'
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hm, hc⟩
      exact ⟨hm, Ideal.map_le_iff_le_comap.mpr hc.ge⟩
    · rintro ⟨hm, hKW⟩
      exact ⟨hm, muDecomp_comap_eq_of_isMinimalPrime hWmin (hspan' ▸ hm) (Ideal.map_le_iff_le_comap.mp hKW)⟩
  rw [hfilter, ← muDecompNmud_fibre hDy ψ' hdim hfin hinr (W.map (algebraMap D (logCompletion (Localization.AtPrime y)))) hK hKj hfin']
  have hKmax : W.map (algebraMap D (logCompletion (Localization.AtPrime y))) ≤ maximalIdeal (logCompletion (Localization.AtPrime y)) := by
    rw [Ideal.map_le_iff_le_comap, hcomapmax]
    exact hWy
  have hKne : W.map (algebraMap D (logCompletion (Localization.AtPrime y))) ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hKmax
  have : Nontrivial ((logCompletion (Localization.AtPrime y)) ⧸ W.map (algebraMap D (logCompletion (Localization.AtPrime y)))) := Ideal.Quotient.nontrivial_iff.mpr hKne
  have : IsLocalRing ((logCompletion (Localization.AtPrime y)) ⧸ W.map (algebraMap D (logCompletion (Localization.AtPrime y)))) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hyW : (y.map (Ideal.Quotient.mk W)).IsPrime := muDecompLocal_map_isPrime y W hWy
  obtain ⟨E⟩ := muDecompLocal_completion_quotient_equiv y W hWy
  have hpW : ((ringChar (ResidueField D) : ℕ) : D) ∈ W := by
    rcases hD.vertical with h | ⟨_, h⟩
    · rw [h]
      exact W.zero_mem
    · exact hWmin.le (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem e hj₀)) (h j₀))
  have hEred := muDecompLocal_isReduced hD y W hWy hpW
  have hQred : IsReduced ((logCompletion (Localization.AtPrime y)) ⧸ W.map (algebraMap D (logCompletion (Localization.AtPrime y)))) := isReduced_of_injective E.toRingHom E.injective
  obtain ⟨W', hW'min, -⟩ := Ideal.exists_minimalPrimes_le hKmax
  have hW'I := (muDecomp_isMinimalPrime_of_map hWmin hW'min).1
  have hW'I' : (Ideal.span ((fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) '' ↑(Finset.univ : Finset (Fin J.card)))).IsMinimalPrime W' := hspan' ▸ hW'I
  have hinjW' := muDecompNmud_subMap_injective hDy ψ' hdim hfin hinr hW'I' (hKj.trans hW'min.1.2)
  have hinjK : Function.Injective
      (muDecompSubMap (logCompletion (Localization.AtPrime y)) (fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) (Finset.mem_univ ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)) ψ' (W.map (algebraMap D (logCompletion (Localization.AtPrime y)))) hKj) := by
    intro a b hab
    apply hinjW'
    have hfac : ∀ x, muDecompSubMap (logCompletion (Localization.AtPrime y)) (fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) (Finset.mem_univ ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)) ψ' W' (hKj.trans hW'min.1.2) x =
        Ideal.Quotient.factor hW'min.1.2
          (muDecompSubMap (logCompletion (Localization.AtPrime y)) (fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) (Finset.mem_univ ((J.orderIsoOfFin rfl).symm ⟨j₀, hj₀⟩)) ψ' (W.map (algebraMap D (logCompletion (Localization.AtPrime y)))) hKj x) := fun x => by
      simp only [muDecompSubMap, RingHom.comp_apply, Ideal.Quotient.factor_comp_apply]
    rw [hfac, hfac, hab]
  rw [← muDecompNmud_mu_eq_rank (e := (fun k : Fin J.card => algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k)))) ψ' hfin hcoef hinr hred (W.map (algebraMap D (logCompletion (Localization.AtPrime y)))) hK hKj hQred hinjK]
  unfold muDecompLocalMu
  exact_mod_cast (ClassDDTransport.mu_eq E).symm

private theorem muDecompN_charP {p : ℕ} [Fact p.Prime] (W : Ideal D) [W.IsPrime]
    (hp : (p : D) ∈ W) : CharP (D ⧸ W) p := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  rw [← map_natCast (Ideal.Quotient.mk W), Ideal.Quotient.eq_zero_iff_mem]
  exact hp

private theorem muDecompN_charP_residue {p : ℕ} [Fact p.Prime] (W : Ideal D) [W.IsPrime]
    (hp : (p : D) ∈ W) :
    haveI := muDecomp_quot_isLocalRing D W
    CharP (ResidueField (D ⧸ W)) p := by
  have := muDecomp_quot_isLocalRing D W
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  rw [← map_natCast (residue (D ⧸ W)), ← map_natCast (Ideal.Quotient.mk W),
    Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]

private def muDecompN_residueMap (W : Ideal D) [W.IsPrime] :
    haveI := muDecomp_quot_isLocalRing D W
    ResidueField D →+* ResidueField (D ⧸ W) :=
  have := muDecomp_quot_isLocalRing D W
  Ideal.Quotient.lift (maximalIdeal D) ((residue (D ⧸ W)).comp (Ideal.Quotient.mk W))
    (fun a ha => by
      rw [RingHom.comp_apply, residue_eq_zero_iff,
        ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ ha)

private theorem muDecompN_isClassDD [IsNoetherianRing D] [IsAdicComplete (maximalIdeal D) D]
    (p : ℕ) [Fact p.Prime] [Infinite (ResidueField D)] (W : Ideal D) [W.IsPrime]
    (hp : (p : D) ∈ W) :
    haveI := muDecomp_quot_isLocalRing D W
    IsClassDD (D ⧸ W) := by
  have := muDecomp_quot_isLocalRing D W
  set S := D ⧸ W
  have : IsNoetherianRing S := Ideal.Quotient.isNoetherianRing _
  have hcomp : IsAdicComplete (maximalIdeal S) S :=
    sepFinite_quotient_isAdicComplete W (Ideal.IsPrime.ne_top inferInstance)
  have : IsAdicComplete (maximalIdeal S) S := hcomp
  have : CharP S p := muDecompN_charP W hp
  have : CharP (ResidueField S) p := muDecompN_charP_residue W hp
  refine ⟨inferInstance, hcomp, Infinite.of_injective _ (muDecompN_residueMap W).injective, ?_⟩
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := S)
  obtain ⟨T, hmin, hcard⟩ :=
    Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal S)
  let t : Fin T.card → S := fun i => (T.equivFin.symm i : S)
  have hrange : Set.range t = (T : Set S) := by
    ext x
    refine ⟨?_, fun hx => ⟨T.equivFin ⟨x, hx⟩, by simp [t]⟩⟩
    rintro ⟨i, rfl⟩
    exact (T.equivFin.symm i).2
  have hspan_le : Ideal.span (T : Set S) ≤ maximalIdeal S := hmin.1.2
  have ht : ∀ i, t i ∈ maximalIdeal S := fun i =>
    hspan_le (Ideal.subset_span (T.equivFin.symm i).2)
  have hrad : (Ideal.span (Set.range t)).radical = maximalIdeal S := by
    rw [hrange]
    refine le_antisymm ((maximalIdeal.isMaximal _).isPrime.radical_le_iff.mpr hspan_le) ?_
    refine le_trans ?_ (Ideal.sInf_minimalPrimes (I := Ideal.span (T : Set S))).le
    exact le_sInf fun q (hq : q ∈ (Ideal.span (T : Set S)).minimalPrimes) =>
      hmin.2 hq.1 (le_maximalIdeal hq.1.1.ne_top)
  have hn : ringKrullDim S = (T.card : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hcard]
    rfl
  obtain ⟨Φ, ⟨hΦC, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal S) t ht
  obtain ⟨hfin, hinj⟩ := cohen_finite_injective ι hι hn t ht hrad Φ hΦC hΦX
  have hproj : IsProjection S Φ :=
    { injective := hinj
      isLocalHom := RingHom.IsIntegral.isLocalHom hfin.to_isIntegral hinj
      residue_apply_C := fun c => by
        have h := RingHom.congr_fun hΦC c
        rw [RingHom.comp_apply] at h
        rw [h]
        exact hι c
      finite := hfin }
  refine ⟨T.card, Φ, hproj, fun v d hvd => ?_⟩
  rcases mul_eq_zero.mp hvd with h | h
  · exact Or.inl (hinj (by rw [h, map_zero]))
  · exact Or.inr h

theorem muDecomp_localMu_le [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] {J : Finset (Fin s)} (hJ : J.Nonempty) {W : Ideal D}
    (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W) (hWy : W ≤ y) :
    haveI := hW.isPrime; haveI := muDecomp_quot_isLocalRing D W
    muDecompLocalMu D y W hWy ≤ ClassDD.mu (D ⧸ W) := by
  have := hW.isPrime
  have := muDecomp_quot_isLocalRing D W
  have := hD.isAdicComplete
  have := hD.infinite_residueField
  set p := ringChar (ResidueField D) with hpdef
  have : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have hpW : (p : D) ∈ W := by
    obtain ⟨j, hj⟩ := hJ
    rcases hD.vertical with h | ⟨_, h⟩
    · rw [h]; exact W.zero_mem
    · exact hW.le (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem e hj)) (h j))
  have hDD := muDecompN_isClassDD p W hpW
  have := muDecompN_charP_residue W hpW
  have : (y.map (Ideal.Quotient.mk W)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  exact (LocalInvariant.semicontinuityProof_isClassDD_mu_le hDD p (y.map (Ideal.Quotient.mk W))
    (LocalInvariant.isLocalCompletion_adicCompletion _)).2

private theorem muDecompE_one_le_mu {R : Type u} [CommRing R] [IsLocalRing R] (hR : IsClassDD R) :
    1 ≤ ClassDD.mu R := by
  obtain ⟨n, φ, hφ, hr⟩ := ClassDD.exists_projectionRank_eq_mu hR
  rw [← hr, Nat.one_le_iff_ne_zero]
  intro h0
  have : IsDomain (MvPowerSeries (Fin n) (ResidueField R)) := NoZeroDivisors.to_isDomain _
  letI := φ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n) (ResidueField R)) R := hφ.finite
  obtain ⟨r, hr0, hrk⟩ :=
    (genericRank_eq_zero_iff (R := MvPowerSeries (Fin n) (ResidueField R)) (E := R)).mp h0
  refine hr0 (hφ.injective ?_)
  have h1 := hrk 1
  rw [Algebra.smul_def, mul_one] at h1
  rw [map_zero]
  exact h1

private theorem muDecompE_finsum_dite {α : Type*} (P : α → Prop) (F : ∀ a, P a → ℤ) :
    ∑ᶠ (a : α) (h : P a), F a h = ∑ᶠ a : α, if h : P a then F a h else 0 :=
  finsum_congr fun a => finsum_eq_dif (F a)

theorem muDecomp_logMu_eq_iff [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] {J : Finset (Fin s)} (hJ : ∀ j, j ∈ J ↔ e j ∈ y) {j₀ : Fin s} (hj₀ : j₀ ∈ J)
    (hDy : IsLogGerm (logCompletion (Localization.AtPrime y)) (fun k : Fin J.card =>
      algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) p₀ N₀)
    {κ : Type u} [Field κ] {n : ℕ}
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ →+* D ⧸ Ideal.span {e j₀})
    (hdim : ringKrullDim D = ((n + s : ℕ) : WithBot ℕ∞)) (hψinj : Function.Injective ψ)
    (hψfin : ψ.Finite)
    (hψC : ∀ y : D ⧸ Ideal.span {e j₀}, ∃! c : κ,
      y - ψ (MvPowerSeries.C c) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _))
    (hψt : ∀ i, ψ (MvPowerSeries.X (Sum.inl i)) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _))
    (hψe : ∀ k, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k))
    (hψr : (letI := ψ.toModule;
      genericRank (MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j₀}) κ) (D ⧸ Ideal.span {e j₀})) =
        logMu D e) :
    logMu (logCompletion (Localization.AtPrime y)) (fun k : Fin J.card =>
        algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) =
        logMu D e ↔
      ∀ W (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W), ∃ hWy : W ≤ y,
        muDecompLocalMu D y W hWy = muDecompSubRank D e hj₀ ψ W (muDecomp_span_le D e hj₀ hW) := by
  classical
  have hfin : (Ideal.span (e '' ↑J)).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing D _
  set T := hfin.toFinset with hTdef
  set f : Ideal D → ℤ := fun W => if h : (Ideal.span (e '' ↑J)).IsMinimalPrime W then
    (haveI := h.isPrime; muDecompMult (muDecompList e J j₀) W) *
      (muDecompSubRank D e hj₀ ψ W (muDecomp_span_le D e hj₀ h) : ℤ) else 0 with hfdef
  set g : Ideal D → ℤ := fun W =>
    @dite ℤ ((Ideal.span (e '' ↑J)).IsMinimalPrime W ∧ W ≤ y) (Classical.propDecidable _)
      (fun h => (haveI := h.1.isPrime; muDecompMult (muDecompList e J j₀) W) *
        (muDecompLocalMu D y W h.2 : ℤ)) (fun _ => 0) with hgdef
  have hsum := muDecomp_rank_eq hD hj₀ ψ hψfin hψe
  have hsumy := muDecomp_logMu_completion hD y hJ hj₀ hDy
  rw [hψr, muDecompE_finsum_dite] at hsum
  rw [muDecompE_finsum_dite] at hsumy
  have hf : (logMu D e : ℤ) = ∑ W ∈ T, f W := by
    rw [hsum]
    show ∑ᶠ W, f W = ∑ W ∈ T, f W
    refine finsum_eq_sum_of_support_subset f fun W hW => ?_
    rw [hTdef, Set.Finite.coe_toFinset]
    by_contra h
    exact hW (dif_neg h)
  have hg : (logMu (logCompletion (Localization.AtPrime y)) (fun k : Fin J.card =>
      algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) : ℤ) =
      ∑ W ∈ T, g W := by
    rw [hsumy]
    show ∑ᶠ W, g W = ∑ W ∈ T, g W
    refine finsum_eq_sum_of_support_subset g fun W hW => ?_
    rw [hTdef, Set.Finite.coe_toFinset]
    by_contra h
    exact hW (dif_neg fun h1 => h h1.1)
  have hp : ∀ W, (Ideal.span (e '' ↑J)).IsMinimalPrime W →
      (((ringChar (ResidueField D) : ℕ) : D) ∈ W) := fun W hW => by
    rcases hD.vertical with h | ⟨_, h⟩
    · rw [h]; exact W.zero_mem
    · exact hW.le (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem e hj₀)) (h j₀))
  have hr1 : ∀ W (hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W),
      1 ≤ muDecompSubRank D e hj₀ ψ W (muDecomp_span_le D e hj₀ hW) := by
    intro W hW
    haveI := hW.isPrime
    haveI := muDecomp_quot_isLocalRing D W
    haveI := hD.isAdicComplete
    haveI := hD.infinite_residueField
    haveI : Fact (ringChar (ResidueField D)).Prime := ⟨hD.prime_residueChar⟩
    exact (muDecompE_one_le_mu (muDecompN_isClassDD _ W (hp W hW))).trans
      (muDecomp_mu_le_subRank hD hj₀ ψ hdim hψinj hψfin hψC hψt hψe hW)
  have hle : ∀ W ∈ T, g W ≤ f W := by
    intro W _
    simp only [hfdef, hgdef]
    by_cases h1 : (Ideal.span (e '' ↑J)).IsMinimalPrime W ∧ W ≤ y
    · rw [dif_pos h1, dif_pos h1.1]
      have hm := muDecomp_one_le_mult hD hj₀ h1.1
      have hl := muDecomp_localMu_le hD y ⟨j₀, hj₀⟩ h1.1 h1.2
      have hr' := muDecomp_mu_le_subRank hD hj₀ ψ hdim hψinj hψfin hψC hψt hψe h1.1
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl.trans hr') (by omega)
    · rw [dif_neg h1]
      by_cases h2 : (Ideal.span (e '' ↑J)).IsMinimalPrime W
      · rw [dif_pos h2]
        have hm := muDecomp_one_le_mult hD hj₀ h2
        exact mul_nonneg (by omega) (Int.natCast_nonneg _)
      · rw [dif_neg h2]
  have key : logMu (logCompletion (Localization.AtPrime y)) (fun k : Fin J.card =>
      algebraMap D (logCompletion (Localization.AtPrime y)) (e (J.orderEmbOfFin rfl k))) =
        logMu D e ↔ ∑ W ∈ T, g W = ∑ W ∈ T, f W := by
    rw [← hf, ← hg]
    exact Int.natCast_inj.symm
  rw [key, Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro h W hW
    have hWT : W ∈ T := hfin.mem_toFinset.2 hW
    have hfg := h W hWT
    have hm := muDecomp_one_le_mult hD hj₀ hW
    have hr := hr1 W hW
    by_cases hWy : W ≤ y
    · refine ⟨hWy, ?_⟩
      simp only [hfdef, hgdef, dif_pos (And.intro hW hWy), dif_pos hW] at hfg
      have h' := mul_left_cancel₀ (show (haveI := hW.isPrime;
        muDecompMult (muDecompList e J j₀) W) ≠ 0 by omega) hfg
      exact_mod_cast h'
    · exfalso
      simp only [hfdef, hgdef, dif_neg (fun h1 : _ ∧ W ≤ y => hWy h1.2), dif_pos hW] at hfg
      have : (0 : ℤ) < (haveI := hW.isPrime; muDecompMult (muDecompList e J j₀) W) *
          (muDecompSubRank D e hj₀ ψ W (muDecomp_span_le D e hj₀ hW) : ℤ) :=
        mul_pos (by omega) (by exact_mod_cast hr)
      omega
  · intro h W hWT
    have hW : (Ideal.span (e '' ↑J)).IsMinimalPrime W := hfin.mem_toFinset.1 hWT
    obtain ⟨hWy, heq⟩ := h W hW
    simp only [hfdef, hgdef, dif_pos (And.intro hW hWy), dif_pos hW, heq]

end Germ

end LargeCharacteristic.Mixed

end
