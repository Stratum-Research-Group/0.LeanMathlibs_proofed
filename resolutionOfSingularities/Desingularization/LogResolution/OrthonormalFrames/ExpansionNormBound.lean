import Desingularization.LogResolution.OrthonormalFrames.FiberSeriesHasseDerivative
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.FiberSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma norm_sum_le_of_forall_le_of_nonneg {Q : Type*} [NormedField Q] [IsUltrametricDist Q] {ι : Type*} (s : Finset ι)
    (f : ι → Q) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma hasBoundedCoeffs_expansion {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [Algebra k Q]
    {η : K →ₐ[k] Q} {M B₀ : IntermediateField k K} {m : ℕ} (H : PolydiscHull η M B₀ m) (h : M) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H.ex h) := by
  refine ⟨‖η h‖, fun I => ?_⟩
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, H.const]
  · by_cases hh : h = 0
    · subst hh; simp
    · exact (H.cls h hh I hI).le

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S : TangentModelData p ι t j} {hj : j ≤ n}
  {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S hj w E}

theorem norm_le_supNorm_sum_smul_expansion (hT : OrthonormalTaylorExpansion.{u}) (Y : TaylorData L) (Hx : PolydiscHull L.η Y.S.M (baseSubfield k t j) (n - j))
    (e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (Ψ₀ : Y.S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) (hover : IsHullOver Hx Ψ₀)
    (hcoef : ∀ h I, coeff I (Ψ₀ h) = coeff (Finsupp.mapDomain e I) (restrictToFiber (j := j) (Y.S.Φ h)))
    (hval : ∀ d : ℝ, 0 < d → ∃ μ : L.Kj, ‖μ‖ = d)
    (r : ℕ) (h : Fin r → Y.S.M) (A : Matrix (Fin r) (Fin r) L.Kj)
    (hyp : ∀ (y : Fin r → L.Kj) a, ‖y a‖ ≤ ‖∑ b, (y b : E.Q) * ∑ l, (A b l : E.Q) * L.η (h l)‖)
    (y : Fin r → E.Q) (a : Fin r) :
    ‖y a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • ∑ l, (A b l : E.Q) • Hx.ex (h l)) := by
  classical
  have hmem : ∀ l, ((h l : Y.S.M) : K) ∈ S.M := fun l => by rw [← Y.M_eq]; exact (h l).2
  let h₀ : Fin r → S.M := fun l => ⟨(h l : K), hmem l⟩
  have hgb : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ (h₀ l)) := fun l => ⟨‖ι (h l)‖, fun I => S.vc.contr (h₀ l) I⟩
  let φ : Fin r → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj := fun l => fiberSeries L (S.Φ (h₀ l))
  have hφb : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (φ l) := fun l => hasBoundedCoeffs_fiberSeries L (hgb l)
  have hζφ : ∀ l (J : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv J (φ l))),
      (L.ζ ⟨hasseDeriv J (φ l), hb⟩ : E.Q) = coeff (Finsupp.mapDomain Subtype.val J) (Y.S.Φ (h l)) := by
    intro l J hb
    have hb' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv (Finsupp.mapDomain Subtype.val J) (S.Φ (h₀ l))) := hasBoundedCoeffs_hasseDeriv _ (hgb l)
    rw [boundedSeriesEmbedding_hasseDeriv_fiberSeries L (hgb l) J hb ⟨_, (L.O_eq _).2 hb'⟩ rfl]
    exact (Y.Φ_eq (h₀ l) (h l) _ ⟨_, (L.O_eq _).2 hb'⟩ rfl rfl).symm
  have hζφ0 : ∀ l, (L.ζ ⟨φ l, hφb l⟩ : E.Q) = L.η (h l) := by
    intro l
    have e0 : (⟨φ l, hφb l⟩ : {f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f}) =
        ⟨hasseDeriv 0 (φ l), by rw [hasseDeriv_zero]; exact hφb l⟩ := Subtype.ext (hasseDeriv_zero _).symm
    rw [e0, hζφ, Finsupp.mapDomain_zero, coeff_zero_eq_constantCoeff_apply, Y.S.vc.const]
    rfl
  let a' : Fin r → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj := fun b => ∑ l, A b l • φ l
  have ha'b : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a' b) := fun b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hφb l)
  have hζa' : ∀ b, (L.ζ ⟨a' b, ha'b b⟩ : E.Q) = ∑ l, (A b l : E.Q) * L.η (h l) := by
    intro b; rw [boundedSeriesEmbedding_sum L Finset.univ (A b) φ hφb _ rfl]; simp only [hζφ0]
  let N : (Fin r → L.Kj) → ℝ := fun c => Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, c b • a' b)
  have hNb : ∀ c : Fin r → L.Kj, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ b, c b • a' b) := fun c =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun b _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (ha'b b)
  have hN : ∀ c : Fin r → L.Kj, N c = ‖∑ b, (c b : E.Q) * ∑ l, (A b l : E.Q) * L.η (h l)‖ := by
    intro c
    show Desingularization.NonarchimedeanAnalysis.supNorm _ = _
    rw [← L.ζ_iso ⟨_, hNb c⟩]
    show ‖(L.ζ ⟨_, hNb c⟩ : E.Q)‖ = _
    rw [boundedSeriesEmbedding_sum L Finset.univ c a' ha'b _ rfl]; simp only [hζa']
  have hadd : ∀ x y : Fin r → L.Kj, N (x + y) ≤ max (N x) (N y) := by
    intro x y
    show Desingularization.NonarchimedeanAnalysis.supNorm _ ≤ max (Desingularization.NonarchimedeanAnalysis.supNorm _) (Desingularization.NonarchimedeanAnalysis.supNorm _)
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (hNb x) (hNb y)
  have hsmulN : ∀ (c : L.Kj) (x : Fin r → L.Kj), N (c • x) = ‖c‖ * N x := by
    intro c x
    show Desingularization.NonarchimedeanAnalysis.supNorm _ = ‖c‖ * Desingularization.NonarchimedeanAnalysis.supNorm _
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul c (hNb x)
  have hdom : ∀ (c : Fin r → L.Kj) i, ‖c i‖ ≤ N c := fun c i => (hyp c i).trans (hN c).ge
  have hx : ∀ (c : Fin r → L.Kj) i, ‖c i‖ ≤ N (∑ i, c i • (Pi.single i 1 : Fin r → L.Kj)) := by
    intro c i
    have : ∑ i, c i • (Pi.single i 1 : Fin r → L.Kj) = c := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]; exact hdom c i
  obtain ⟨zv, -, hxz, hz1, hzon⟩ := Desingularization.FiniteGeneration.UltrametricBestApproximation.exists_orthonormal_span_eq hadd hsmulN L.Kj_sph hval r (fun b => Pi.single b 1) hx
  choose B hB using fun b => (Submodule.mem_span_range_iff_exists_fun L.Kj).1 (hxz b)
  have hBC : ∀ b b', ∑ i, B b i * zv i b' = if b' = b then 1 else 0 := by
    intro b b'
    have := congrFun (hB b) b'
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] using this
  have hCint : ∀ i a, ‖zv i a‖ ≤ 1 := fun i a => (hdom (zv i) a).trans (hz1 i)
  let z : Fin r → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) L.Kj := fun i => ∑ b, zv i b • a' b
  have hzb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (z i) := fun i => hNb (zv i)
  have hzexp : ∀ d : Fin r → L.Kj, ∑ i, d i • z i = ∑ b, (∑ i, d i • zv i) b • a' b := by
    intro d
    simp only [z, Finset.smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_smul]
    exact Finset.sum_comm
  have horth : ∀ (d : Fin r → L.Kj) i, ‖d i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', d i' • z i') := by
    intro d i; rw [hzexp]; exact hzon d i
  let G : Fin r → (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) → E.Q := fun b I =>
    ∑ l, (A b l : E.Q) * coeff (Finsupp.mapDomain Subtype.val I) (Y.S.Φ (h l))
  have hζz : ∀ i I (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv I (z i))),
      (L.ζ ⟨hasseDeriv I (z i), hb⟩ : E.Q) = ∑ b, (zv i b : E.Q) * G b I := by
    intro i I hb
    have hb1 : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv I (a' b)) := fun b => hasBoundedCoeffs_hasseDeriv I (ha'b b)
    rw [boundedSeriesEmbedding_sum L Finset.univ (zv i) (fun b => hasseDeriv I (a' b)) hb1 _ (hasseDeriv_sum_smul _ _ _ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [boundedSeriesEmbedding_sum L Finset.univ (A b) (fun l => hasseDeriv I (φ l)) (fun l => hasBoundedCoeffs_hasseDeriv I (hφb l)) _
      (hasseDeriv_sum_smul _ _ _ _)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hζφ]
  obtain ⟨c', hc'aut, hc'0, hc'Ψ⟩ := hover
  have hFexb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ b, y b • ∑ l, (A b l : E.Q) • Hx.ex (h l)) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun b _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_expansion Hx (h l)))
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 c' := fun m => ⟨(hc'aut.1 m).1, by rw [hc'0 m, norm_zero]⟩
  have hS : HasSubst c' := hasSubst_of_constantCoeff_zero hc'0
  have hFΨ : ∑ b, y b • ∑ l, (A b l : E.Q) • Ψ₀ (h l) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp c' (∑ b, y b • ∑ l, (A b l : E.Q) • Hx.ex (h l)) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hc'0, ← coe_substAlgHom hS]
    simp only [map_sum, map_smul, coe_substAlgHom, hc'Ψ]
  have hFΨb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ b, y b • ∑ l, (A b l : E.Q) • Ψ₀ (h l)) := by
    rw [hFΨ]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm le_rfl zero_le_one hFexb
  have hsupF : Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • ∑ l, (A b l : E.Q) • Ψ₀ (h l)) ≤
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • ∑ l, (A b l : E.Q) • Hx.ex (h l)) := by
    rw [hFΨ]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hadm le_rfl zero_le_one hFexb
  have hmd : ∀ I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ, Finsupp.mapDomain e (Finsupp.mapDomain e.symm I) = I := fun I => by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  have hfib : ∀ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ),
      coeff I (restrictToFiber (j := j) f) = coeff (Finsupp.mapDomain Subtype.val I) f := fun _ _ => rfl
  have hcoeffF : ∀ I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ,
      ‖∑ b, y b * G b I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • ∑ l, (A b l : E.Q) • Hx.ex (h l)) := by
    intro I
    refine le_trans ?_ hsupF
    calc ‖∑ b, y b * G b I‖ =
          ‖coeff (Finsupp.mapDomain e.symm I) (∑ b, y b • ∑ l, (A b l : E.Q) • Ψ₀ (h l))‖ := by
          congr 1
          simp only [G, map_sum, coeff_smul, hcoef, hmd, hfib, smul_eq_mul]
      _ ≤ _ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hFΨb _
  have hBC' : ∀ b b', ∑ i, (B b i : E.Q) * (zv i b' : E.Q) = if b' = b then 1 else 0 := by
    intro b b'
    have h1 := congrArg (fun x : L.Kj => (x : E.Q)) (hBC b b')
    by_cases hbb : b' = b
    · simp only [hbb, if_true] at h1 ⊢; push_cast at h1; exact h1
    · simp only [hbb, if_false] at h1 ⊢; push_cast at h1; exact h1
  let cc : Fin r → E.Q := fun i => ∑ b, y b * (B b i : E.Q)
  have hδ : ∀ b', ∑ i, cc i * (zv i b' : E.Q) = y b' := by
    intro b'
    simp only [cc, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hBC', mul_ite, mul_one, mul_zero]
    simp
  have hcc : ∀ i (ε : ℝ), 0 < ε →
      ‖cc i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • ∑ l, (A b l : E.Q) • Hx.ex (h l)) + ε := by
    intro i ε hε
    obtain ⟨I, hI⟩ := hT L.Kj E.Q (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) r z (fun f => (L.ζ f : E.Q))
      (fun f g h hh => by rw [L.ζ_add f g h hh, Subfield.coe_add])
      (fun f g h hh => by rw [L.ζ_mul f g h hh, Subfield.coe_mul])
      (fun f => L.ζ_iso f) (fun i => ⟨hzb i, hz1 i⟩) horth
      (fun i I => ⟨hasseDeriv I (z i), hasBoundedCoeffs_hasseDeriv I (hzb i)⟩) (fun _ _ => rfl) cc i ε hε
    have : ∑ i', cc i' * (L.ζ ⟨hasseDeriv I (z i'), hasBoundedCoeffs_hasseDeriv I (hzb i')⟩ : E.Q) = ∑ b, y b * G b I := by
      simp only [hζz, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hδ]
    have h2 := hcoeffF I
    rw [← this] at h2
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [← hδ a]
  have hs0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (∑ b, y b • ∑ l, (A b l : E.Q) • Hx.ex (h l))
  refine norm_sum_le_of_forall_le_of_nonneg _ _ (by linarith) fun i _ => ?_
  rw [norm_mul]
  calc ‖cc i‖ * ‖(zv i a : E.Q)‖ ≤ (Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • ∑ l, (A b l : E.Q) • Hx.ex (h l)) + ε) * 1 :=
        mul_le_mul (hcc i ε hε) (hCint i a) (norm_nonneg _) (by linarith)
    _ = _ := mul_one _
end
end Desingularization.LogResolution.DeckTransformations.FiberSeries
