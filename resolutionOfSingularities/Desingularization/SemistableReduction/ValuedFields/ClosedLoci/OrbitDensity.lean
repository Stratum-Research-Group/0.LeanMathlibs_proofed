import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.GroupIsometries
open scoped NNReal Cardinal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullDensity

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem orbitDensity_pos (hFV : fiberVolume k p) (hFG : genericFiber k p) (hTM : tensorMul.{u}) (hUE : universalEmbedding.{u})
    (hGlobalFrame : GlobalFrames.ExistsGlobalFrame k p) (hL : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u})
    {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {m : ℕ} (hm : 0 < m)
    (B : IntermediateField k L) (y : Fin m → L) (η : L →ₐ[k] P)
    (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)
    (hbig : LargeAction k P) (hy : IsRelativelySeparating B y) (hfib : IsFibration B y η Ψ) (hJ : JacobianCondition Ψ) (hCC : ConnectedComponents η Ψ)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q) (hQ : LargeAction k Q)
    (hi : iso i) (hcard : #(MvPowerSeries (Fin m) P) < #(residue Q))
    (Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q) (hΨ' : ∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) :
    HasDenseOrbit B (i.comp η) Ψ' := by
  classical
  intro r c h
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : IsAlgClosed P := hbig.ac
  haveI : IsAlgClosed Q := hQ.ac
  haveI : PerfectRing P p := PerfectField.toPerfectRing p
  obtain ⟨G⟩ := hGlobalFrame m P hbig
  haveI : CharP G.E p := charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p
  have hAtt : IsAttracting Ψ := attained_of B y hy η Ψ hfib.ctr hbig.onto hJ
  have hΨb : ∀ h, IsBounded (Ψ h) := fun h => ⟨_, hfib.ctr.contr h⟩
  have hΨO : ∀ h, Ψ h ∈ G.O := fun h => (G.O_eq _).2 (hΨb h)
  let ΨO : L →+* G.O := (Ψ : L →+* MvPowerSeries (Fin m) P).codRestrict G.O hΨO
  have hΨOv : ∀ h, ΨO h = ⟨Ψ h, hΨO h⟩ := fun h => rfl
  have hcoeAlg : ∀ a : P, ((algebraMap P G.O a : G.O) : MvPowerSeries (Fin m) P) = C a := by
    intro a; rw [Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply]; rfl
  let iE : P →+* G.E := G.ψ.comp (algebraMap P G.O)
  have hiE : iso iE := fun a => by
    show ‖G.ψ (algebraMap P G.O a)‖ = ‖a‖
    rw [G.iso, hcoeAlg, supNorm_C]
  obtain ⟨d, y', D, -, h1, ho, hD⟩ := exists_orthonormalBasis hbig.sph hbig.onto G.O G.O_eq G.E G.ψ G.iso (specialization Ψ)
    hAtt (fun s => Ψ (h s)) (fun s => Submodule.subset_span ⟨h s, rfl⟩) (fun s => hΨb _)
  let yO : Fin d → G.O := fun b => ⟨y' b, (G.O_eq _).2 ⟨1, h1 b⟩⟩
  let c' : Fin d → Q := fun b => ∑ s, c s * i (D s b)
  have hsumO : ∀ c0 : Fin d → P, ((∑ b, c0 b • yO b : G.O) : MvPowerSeries (Fin m) P) =
      ∑ b, c0 b • y' b := by
    intro c0; simp [yO]
  have hx : ∀ (c0 : Fin d → P) s, ‖c0 s‖ ≤ ‖∑ s', iE (c0 s') * G.ψ (yO s')‖ := by
    intro c0 s
    have e1 : ∑ s', iE (c0 s') * G.ψ (yO s') = G.ψ (∑ s', c0 s' • yO s') := by
      simp only [map_sum, Algebra.smul_def, map_mul, iE, RingHom.coe_comp, Function.comp_apply]
    rw [e1, G.iso, hsumO]
    obtain ⟨J, hJ'⟩ := ho c0 s
    exact hJ'.trans (norm_coeff_le_supNorm (hasBoundedCoeffs_sum _ _ fun b _ => hasBoundedCoeffs_smul _ ⟨1, h1 b⟩) J)
  haveI : Infinite (MvPowerSeries (Fin m) P) := by
    haveI := infinite_finsupp_fin hm
    refine Infinite.of_injective (fun I : Fin m →₀ ℕ => (MvPowerSeries.monomial I (1 : P) : MvPowerSeries (Fin m) P))
      fun I J hImageEq => ?_
    have := congrArg (coeff I) hImageEq
    simp only at this
    rw [coeff_monomial, coeff_monomial, if_pos rfl] at this
    split_ifs at this with h'
    · exact h'
    · exact absurd this one_ne_zero
  have hPκ : #P ≤ #(MvPowerSeries (Fin m) P) :=
    Cardinal.mk_le_of_injective (f := fun a : P => (C a : MvPowerSeries (Fin m) P)) fun a b hab => by
      simpa using congrArg (coeff 0) hab
  have hωκ : ℵ₀ ≤ #(MvPowerSeries (Fin m) P) := Cardinal.aleph0_le_mk _
  obtain ⟨ξ, hξ, hξc, hξo⟩ := exists_xi ⟨hbig.ac, hbig.sph, hbig.onto⟩ ⟨hQ.ac, hQ.sph, hQ.onto⟩
    hTM hUE G.E iE hiE (i : P →+* Q) hi (fun b => G.ψ (yO b)) hx c' _ (card_exceptionalSet_le hm G) hPκ hωκ hcard
  have hΨalg : ∀ a : k, ΨO (algebraMap k L a) = algebraMap P G.O (algebraMap k P a) := by
    intro a; apply Subtype.ext
    show Ψ (algebraMap k L a) = _
    rw [hcoeAlg, Ψ.commutes, MvPowerSeries.algebraMap_apply]
  let η₁ : L →ₐ[k] Q :=
    { toRingHom := ξ.comp (G.ψ.comp ΨO)
      commutes' := fun a => by
        show ξ (G.ψ (ΨO (algebraMap k L a))) = algebraMap k Q a
        rw [hΨalg]; exact (hξc _).trans (i.commutes a) }
  have hnear : ∀ h' : L, h' ≠ 0 → ‖η₁ h' - (i.comp η) h'‖ < ‖(i.comp η) h'‖ := by
    intro h' hh
    have e1 : (i.comp η) h' = ξ (iE (η h')) := (hξc _).symm
    have e2 : η₁ h' - (i.comp η) h' = ξ (G.ψ (ΨO h' - algebraMap P G.O (η h'))) := by
      rw [e1, map_sub, map_sub]; rfl
    rw [e2, hξ, G.iso]
    have e3 : ((ΨO h' - algebraMap P G.O (η h') : G.O) : MvPowerSeries (Fin m) P) =
        Ψ h' - C (η h') := by
      rw [AddSubgroupClass.coe_sub, hcoeAlg]; rfl
    rw [e3, AlgHom.comp_apply, hi]
    exact supNorm_sub_lt hfib.ctr hAtt hCC hh
  obtain ⟨ρ, hρG, hρη⟩ := exists_rho hQ.sph hL (i.comp η) η₁ hnear
  have hρiso : iso ρ := isometry_of_mem_group ρ hρG
  have hX : ∀ l, (X l : MvPowerSeries (Fin m) P) ∈ G.O := fun l => (G.O_eq _).2 (hasBoundedCoeffs_X l)
  have huX : ∀ l, G.ψ ⟨X l, hX l⟩ = G.ψ (G.u l) :=
    fun l => congrArg G.ψ (Subtype.ext (G.u_eq l).symm)
  have hOrthogonalBasis : IsOrthogonalBasis p (Sum.elim (fun l => G.ψ ⟨X l, hX l⟩) (Fin.elim0 : Fin 0 → G.E)) := by
    have := orthogonalPullback_comp G.opb (Equiv.sumEmpty (Fin m) (Fin 0))
    convert this using 1
    funext j
    rcases j with l | j
    · simp [huX]
    · exact j.elim0
  have hTay : IsTaylorSeries (Sum.elim (fun l => G.ψ ⟨X l, hX l⟩) (Fin.elim0 : Fin 0 → G.E)) (taylorSeries G.taylor) :=
    isTaylorSeries_taylorSeries _ G.taylor G.taylor_coeff (fun l => by rw [huX]; exact G.taylor_unit l) G.taylor_le
  obtain ⟨-, -, hgen⟩ := hFG L P m B y η Ψ hbig hy hfib G.O G.O_eq hΨO hX G.E G.ψ 0 Fin.elim0
    (taylorSeries G.taylor) G.iso hOrthogonalBasis hTay
  obtain ⟨η₁', Ψ₁, hη₁', hΨ₁c, hΨ₁F⟩ := hgen Q ξ i ρ hQ hξ hρiso hξc (fun h' => hρη h')
  have hη₁eq : η₁' = η₁ := AlgHom.ext fun h' => hη₁' h'
  rw [hη₁eq] at hΨ₁F
  let i' : P →ₐ[k] Q := (ρ : Q ≃ₐ[k] Q).toAlgHom.comp i
  have hi' : iso i' := fun a => by
    show ‖ρ (i a)‖ = ‖a‖
    rw [hρiso, hi]
  obtain ⟨Ψρ, hΨρ, hΨρF⟩ := (hFV L P m B y η Ψ hbig hy hfib).1 Q i' hi'
  have hi'η : i'.comp η = η₁ := AlgHom.ext fun h' => hρη h'
  rw [hi'η] at hΨρF
  have hGh : MemValueGroupHull B (i.comp η) Ψ' ρ := by
    refine ⟨hρG, fun b hb => ?_, fun r₀ c₀ h₀ => ?_⟩
    · rw [hρη]
      show ξ (G.ψ (ΨO b)) = i (η b)
      have : ΨO b = algebraMap P G.O (η b) := by
        apply Subtype.ext; show Ψ b = _; rw [hcoeAlg, hfib.ctr.cst b hb]
      rw [this]; exact hξc _
    · have hMaxContactCover := denseRange_orbit hbig.sph hbig.onto G Ψ hΨb hAtt (i : P →+* Q) hi ξ hξ hξc
        (fun h' => Ψ₁ h') (fun h' I => by rw [hΨ₁c, coeff_taylorSeries]) (fun s => ρ (c₀ s)) h₀
      have hfibeq := supNorm_eq_of_fiber hΨ₁F hΨρF (fun s => ρ (c₀ s)) h₀
      have hmapρ : ∑ s, ρ (c₀ s) • Ψρ (h₀ s) = map (ρ : Q →+* Q) (∑ s, c₀ s • Ψ' (h₀ s)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ext I
        simp [coeff_map, hΨρ, hΨ', coeff_smul, i']
      calc supNorm (∑ s, ρ (c₀ s) • Ψ' (h₀ s))
          = supNorm (∑ s, ρ (c₀ s) • map (i : P →+* Q) (Ψ (h₀ s))) := by simp only [hΨ']
        _ = supNorm (∑ s, ρ (c₀ s) • Ψ₁ (h₀ s)) := hMaxContactCover.symm
        _ = supNorm (∑ s, ρ (c₀ s) • Ψρ (h₀ s)) := hfibeq.symm
        _ = supNorm (map (ρ : Q →+* Q) (∑ s, c₀ s • Ψ' (h₀ s))) := by rw [hmapρ]
        _ = supNorm (∑ s, c₀ s • Ψ' (h₀ s)) := supNorm_map_of_isometry (ρ : Q →+* Q) (fun x => hρiso x) _
  refine ⟨ρ, hGh, ?_⟩
  have hΨOD : ∀ s, ΨO (h s) = ∑ b, D s b • yO b :=
    fun s => Subtype.ext (by rw [hsumO]; exact hD s)
  have hval1 : ∑ s, c s * ρ ((i.comp η) (h s)) = ∑ b, c' b * ξ (G.ψ (yO b)) := by
    simp only [hρη]
    show ∑ s, c s * ξ (G.ψ (ΨO (h s))) = _
    simp only [hΨOD, map_sum, Algebra.smul_def, map_mul]
    have e : ∀ s b, ξ (G.ψ (algebraMap P G.O (D s b))) = i (D s b) := fun s b => hξc _
    simp only [e]
    have := sum_regroup (Q := Q) (M := Q) c (fun s b => i (D s b)) (fun b => ξ (G.ψ (yO b)))
    simpa [smul_eq_mul] using this
  have hval2 : ∑ s, c s • Ψ' (h s) = ∑ b, c' b • map (i : P →+* Q) (y' b) := by
    have e : ∀ s, Ψ' (h s) = ∑ b, i (D s b) • map (i : P →+* Q) (y' b) := by
      intro s; rw [hΨ', hD s, map_sum]; simp only [map_smul_powerSeries]; rfl
    simp only [e]; exact sum_regroup c (fun s b => i (D s b)) _
  rw [hval1, hval2]
  have hy1 : ∀ b J, ‖coeff J (map (i : P →+* Q) (y' b))‖ ≤ 1 := fun b J => by
    rw [coeff_map]; exact (hi _).le.trans (h1 b J)
  have hbd : IsBounded (∑ b, c' b • map (i : P →+* Q) (y' b)) :=
    hasBoundedCoeffs_sum _ _ fun b _ => hasBoundedCoeffs_smul _ ⟨1, hy1 b⟩
  have hξy : ∀ b, ‖ξ (G.ψ (yO b))‖ ≤ 1 := fun b => by
    rw [hξ, G.iso]; exact supNorm_le zero_le_one (h1 b)
  apply le_antisymm
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (supNorm_nonneg _) fun b _ => ?_
    rw [norm_mul]
    obtain ⟨J, hJ⟩ := isOrthogonal_map (i : P →+* Q) hi y' h1 ho c' b
    calc ‖c' b‖ * ‖ξ (G.ψ (yO b))‖ ≤ ‖c' b‖ * 1 :=
          mul_le_mul_of_nonneg_left (hξy b) (norm_nonneg _)
      _ = ‖c' b‖ := mul_one _
      _ ≤ _ := hJ.trans (norm_coeff_le_supNorm hbd J)
  · refine supNorm_le (norm_nonneg _) ?_
    refine coeffBounded_sum _ (norm_nonneg _) _ fun b _ => ?_
    exact ((show changeOfBasis 1 (map (i : P →+* Q) (y' b)) from hy1 b).smul (c' b)).mono
      (by rw [mul_one]; exact hξo b)

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullDensity
