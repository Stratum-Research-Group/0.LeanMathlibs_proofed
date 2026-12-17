import Desingularization.SemistableReduction.InitialFrames.ResiduePolydiscExpansion
import Desingularization.HahnEmbedding.ResidueAutomorphism
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

def idExtension (E : BigIsometricExtension k P) : BigIsometricExtension k E.Q where
  Q := E.Q
  big := E.big
  i := AlgHom.id k E.Q
  iso := fun _ => rfl

def iterateFrobeniusToIntermediateField [hp : Fact p.Prime] [CharP K p] (M : IntermediateField k K) (a : ℕ)
    (hM : ∀ g : K, g ^ p ^ a ∈ M) : K →+* M where
  toFun g := ⟨g ^ p ^ a, hM g⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' x y := Subtype.ext (mul_pow x y _)
  map_zero' := Subtype.ext (zero_pow (pow_ne_zero _ hp.out.ne_zero))
  map_add' x y := by
    exact Subtype.ext (add_pow_char_pow x y p a)

theorem supN_sum_smul_smoothModelHull_le_fullHull [hp : Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.FullHull) {r : ℕ}
    (c : Fin r → E.Q) (h : Fin r → Y.S.M) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • hJ.Hj.ex (h s)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Z.H.ex ⟨(h s : K), trivial⟩) := by
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : ExpChar E.Q p := ExpChar.prime hp.out
  have : IsAlgClosed E.Q := E.big.ac
  have : PerfectRing E.Q p := PerfectField.toPerfectRing p
  have : CompleteSpace E.Q := Desingularization.AbsorbingWords.GaussPointIsometries.completeSpace_of_sphericallyComplete E.big.sph
  obtain ⟨e, Ψ0, hov0, -⟩ := hJ.Hj_over
  obtain ⟨Ψ, hov, hpoly⟩ := Z.ovr
  rw [← supN_sum_smul_eq_of_hasResiduePolydisc hJ.Hj hov0 c h, ← supN_sum_smul_eq_of_hasResiduePolydisc Z.H hov c (fun s => ⟨h s, trivial⟩)]
  obtain ⟨c0, hc0, hc00, hc0e⟩ := hov0
  have hs0 := hasSubst_of_constantCoeff_zero hc00
  have hΨ0c : ∀ g, constantCoeff (Ψ0 g) = L.η g := fun g => by
    rw [← hc0e, Desingularization.Ultralimits.CoefficientVanishing.constantCoeff_subst_of_constantCoeff_eq_zero hc00, hJ.Hj.const]
  have hΨ0le : ∀ g I, ‖coeff I (Ψ0 g)‖ ≤ ‖L.η g‖ := fun g I => by
    classical
    rw [← hc0e]
    exact Desingularization.Ultralimits.CoefficientVanishing.norm_coeff_subst_le zero_le_one hc00 (fun s J => (hc0.1 s).1 J)
      (norm_nonneg _) (fun d => by rw [one_pow, mul_one]; exact norm_coeff_expansion_le hJ.Hj g d) I
  have hΨ0b : ∀ g : Y.S.M, (g : K) ∈ adjoinInitial k t j → Ψ0 g = C (L.η g) := fun g hg => by
    rw [← hc0e, hJ.Hj.base g hg, subst_C]
  set a := Y.S.a with ha
  set q := p ^ a with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  let fM := iterateFrobeniusToIntermediateField (k := k) Y.S.M a Y.S.pow_mem
  let finv : E.Q ≃+* E.Q := (iterateFrobeniusEquiv E.Q p a).symm
  have hfinv : ∀ x, finv x ^ q = x := fun x => by
    have := (iterateFrobeniusEquiv E.Q p a).apply_symm_apply x
    rwa [iterateFrobeniusEquiv_def] at this
  have hfinvq : ∀ x, finv (x ^ q) = x := fun x => by
    rw [hq, ← iterateFrobeniusEquiv_def]; exact (iterateFrobeniusEquiv E.Q p a).symm_apply_apply x
  have hnf : ∀ x, ‖finv x‖ ^ q = ‖x‖ := fun x => by rw [← norm_pow, hfinv]
  let ΨR : K →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q :=
    (MvPowerSeries.map (finv : E.Q →+* E.Q)).comp ((Ψ0 : Y.S.M →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q).comp fM)
  have hΨR : ∀ g, ΨR g = map (finv : E.Q →+* E.Q) (Ψ0 ⟨g ^ q, Y.S.pow_mem g⟩) := fun g => rfl
  let Ψ' : (⊤ : IntermediateField k K) →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q :=
    { ΨR.comp ((⊤ : IntermediateField k K).val : (⊤ : IntermediateField k K) →+* K) with
      commutes' := fun c => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
          AlgHom.commutes]
        rw [hΨR]
        have : (⟨(algebraMap k K c) ^ q, Y.S.pow_mem _⟩ : Y.S.M) = algebraMap k Y.S.M (c ^ q) :=
          Subtype.ext (by simp [map_pow])
        rw [this, AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply,
          map_C, map_pow]
        congr 1
        exact hfinvq _ }
  have hΨ' : ∀ g : (⊤ : IntermediateField k K), Ψ' g = map (finv : E.Q →+* E.Q)
      (Ψ0 ⟨(g : K) ^ q, Y.S.pow_mem g⟩) := fun g => rfl
  have hetaq : ∀ g : K, L.η g ^ q = L.η (g ^ q) := fun g => (map_pow _ _ _).symm
  have hmax1 : ∀ g : (⊤ : IntermediateField k K), constantCoeff (Ψ' g) = (idExtension E).i (L.η g) := by
    intro g
    rw [hΨ', constantCoeff_map, hΨ0c]
    show finv (L.η (g ^ q)) = L.η g
    rw [← hetaq, hfinvq]
  have hmax2 : ∀ (g : (⊤ : IntermediateField k K)) I, ‖coeff I (Ψ' g)‖ ≤ ‖L.η g‖ := by
    intro g I
    rw [hΨ', coeff_map]
    have h1 := hΨ0le ⟨(g : K) ^ q, Y.S.pow_mem g⟩ I
    have h2 : ‖finv (coeff I (Ψ0 ⟨(g : K) ^ q, Y.S.pow_mem g⟩))‖ ^ q ≤ ‖L.η g‖ ^ q := by
      rw [hnf, ← norm_pow, hetaq]; exact h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hq0).1 h2
  have hmax3 : ∀ g : (⊤ : IntermediateField k K), (g : K) ∈ adjoinInitial k t j →
      Ψ' g = C ((idExtension E).i (L.η g)) := by
    intro g hg
    rw [hΨ', hΨ0b _ (pow_mem hg q), map_C]
    show C (finv (L.η (g ^ q))) = C (L.η g)
    rw [← hetaq, hfinvq]
  obtain ⟨τ, hτ, hτe⟩ := hpoly.max (idExtension E) (n - j) Ψ' hmax1 hmax2 hmax3
  let τ' : Fin (n - j) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q := τ
  have hτe' : ∀ g, Ψ' g = subst τ' (Ψ g) := hτe
  have hτ' : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ' l) ∧ constantCoeff (τ' l) = 0 := hτ
  have hst := hasSubst_of_constantCoeff_zero (fun l => (hτ' l).2)
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • Ψ0 (h s)) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨_, hΨ0le (h s)⟩
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • Ψ ⟨(h s : K), trivial⟩) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨_, hpoly.contr ⟨h s, trivial⟩⟩
  have hF'eq : (∑ s, c s • Ψ' ⟨(h s : K), trivial⟩) =
      subst τ' (∑ s, c s • Ψ ⟨(h s : K), trivial⟩) := by
    rw [subst_sum_smul hst]; simp only [hτe']
  have hsub := isBounded_subst_and_supNorm_le_of_coeff_le_one (fun l => (hτ' l).2) (fun l J => (hτ' l).1 J) hGb
  rw [← hF'eq] at hsub
  obtain ⟨hF'b, hF'le⟩ := hsub
  have hinj : Function.Injective (algebraMap E.Q (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q)) := fun x y hxy => by
    have := congrArg constantCoeff hxy
    rwa [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, constantCoeff_C,
      constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at this
  have hCS : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) p := charP_of_injective_algebraMap hinj p
  let frob := iterateFrobenius E.Q p a
  have hfrob : ∀ x, frob x = x ^ q := fun x => iterateFrobenius_def p a x
  have hff : ∀ x, frob (finv x) = x := fun x => by rw [hfrob, hfinv]
  have hmapF' : map frob (∑ s, c s • Ψ' ⟨(h s : K), trivial⟩) = (∑ s, c s • Ψ0 (h s)) ^ q := by
    rw [map_sum, hq, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_pow, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, hfrob, hΨ']
    congr 1
    have hmm : map frob (map (finv : E.Q →+* E.Q) (Ψ0 ⟨(h s : K) ^ q, Y.S.pow_mem _⟩)) =
        Ψ0 ⟨(h s : K) ^ q, Y.S.pow_mem _⟩ := by
      ext I; rw [coeff_map, coeff_map]; exact hff _
    rw [hmm, ← map_pow]
    rfl
  have hsF := (supNorm_map_eq_pow frob q (fun x => by rw [hfrob, norm_pow]) hF'b).2
  rw [hmapF', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hFb q] at hsF
  have heq : Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ' ⟨(h s : K), trivial⟩) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ0 (h s)) :=
    ((pow_left_inj₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hq0).1 hsF).symm
  rw [← heq]; exact hF'le
end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
