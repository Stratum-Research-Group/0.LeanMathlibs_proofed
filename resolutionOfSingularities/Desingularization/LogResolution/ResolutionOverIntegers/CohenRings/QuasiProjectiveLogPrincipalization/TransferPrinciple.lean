import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.StableModelLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogAbsCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermSpace
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.StableModelLocalToGlobal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.BaseBlowupAgreement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.StableModelOnBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.BaseNormSphere
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.BaseSphereInclusion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.PrincipalSeenOnBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.LocalMonomialBoundedness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.StableModelLiftOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.GoodPerfectValuationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTowerExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JoinAtBaseOfBaseGermJoin
open Set Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.Patching Desingularization.Patching Desingularization.Patching.UniformizationData Desingularization.Patching.UniformizationData.SeenByAllFunctions Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereJoinDomOfGermBase
universe u

variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {sd : Fin e → k} {td : Fin m → k} {φ : k →+* k}

theorem transferPrinciple_of_conditions (hExistsCubeTower : ExistsCubeTower k p td) (hGA : BaseGermConditions k p κ red sd td φ) (hGV : GoodPerfectValuationExistsOfAdmissible k p κ red sd td φ)
    (hStep : ExistsSncBaseNearCompact k p κ red sd td φ) (hExistsBaseOnSncOpen : ExistsBaseOnSncOpenOfModel k p κ red sd td φ) (hSL : BaseSphereInclusionMemNormSphere k p κ red sd td φ)
    (hBaseSphereInclusionContinuous : BaseSphereInclusionContinuous k p κ red sd td φ) (hSI : BaseSphereInclusionInjective k p κ red sd td φ) (hSO : TubeNormSphereSubsetRangeBaseInclusion k p κ red sd td φ)
    (hSt : PullbackStableOnBaseOfContainsPow k p κ red sd td φ) (hNo : BaseIdealNormEqIdealNorm k p κ red sd td φ) (hOG : UnitIdealSeenOnBase k p κ red sd td φ)
    (hPS : PrincipalOnBaseIsSeen k p κ red sd td φ) (hOA : NormalizedBlowupCenterAgreesWithBase k p κ red sd td φ) (hST : ExistsModelAgreeingWithBaseBlowup k p κ red sd td φ)
    (hBk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.StableModelOfBaseLiftsToVariety k p κ red sd td φ) (hLo : MonomialBoundednessLocalOverBase k p κ red sd td φ) :
    TransferToAllBases k p κ red sd td φ := by
  intro hB K _ _ _ F h hP hM hF
  letI : TopologicalSpace (NormSphere F.toEquivariantBoundaryVariety) := NormSphere.topology F.toEquivariantBoundaryVariety
  set GX := germOfNormSphere F.toEquivariantBoundaryVariety h hP hM with hGX
  intro Ks hK ψ x y₀ y J s t h0 h1 hs ht
  let a : Fin 3 → RationalIdeal F.toEquivariantBoundaryVariety := ![J, ψ.num, ψ.den]
  have hsa : ∀ l, Desingularization.Patching.UniformizationData.sublevel Ks ψ y ⊆ GX.See (i := 0) s (a l) := by
    intro l w hw
    obtain ⟨hJ, h'⟩ := Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.1 (hs hw)
    obtain ⟨hn, hd⟩ := Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.1 h'
    fin_cases l
    · exact hJ
    · exact hn
    · exact hd
  have hs1 : Desingularization.Patching.UniformizationData.sublevel Ks ψ y ⊆ GX.See (i := 0) s (GX.one 0) := fun w hw => GX.see_sub s _ (hs hw)
  obtain ⟨s', B₀, hvar, hopen, hsnc, hCint, hCeqv⟩ :=
    hStep hB K F h hP hM hF s 3 a (Desingularization.Patching.UniformizationData.sublevel Ks ψ y) (hK.sublevel ψ y).1 hs1 hsa
  have hKBC : Desingularization.Patching.UniformizationData.superlevel (Desingularization.Patching.UniformizationData.sublevel Ks ψ y₀) ψ x ⊆ Desingularization.Patching.UniformizationData.sublevel Ks ψ y := fun w hw => ⟨hw.1.1, hw.1.2.trans h1.le⟩
  have htx : ∀ w ∈ Desingularization.Patching.UniformizationData.superlevel (Desingularization.Patching.UniformizationData.sublevel Ks ψ y₀) ψ x, w ∈ Desingularization.Patching.UniformizationData.superlevel Ks ψ x := fun w hw => ⟨hw.1.1, hw.2⟩
  have htS : ∀ w ∈ Desingularization.Patching.UniformizationData.superlevel (Desingularization.Patching.UniformizationData.sublevel Ks ψ y₀) ψ x, w ∈ GX.See t (GX.idl s') := fun w hw =>
    GX.see_trans t s (GX.idl s') ⟨(ht (htx w hw)).2, (hCeqv (hKBC hw)).2⟩
  have hta : ∀ w ∈ Desingularization.Patching.UniformizationData.superlevel (Desingularization.Patching.UniformizationData.sublevel Ks ψ y₀) ψ x, ∀ l, w ∈ GX.See (i := 0) t (a l) := by
    intro w hw l
    obtain ⟨hJ, h'⟩ := Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.1 (ht (htx w hw)).1
    obtain ⟨hn, hd⟩ := Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.1 h'
    fin_cases l
    · exact hJ
    · exact hn
    · exact hd
  obtain ⟨t'', ht''e, ht''a⟩ := hST hB K F h hP hM hF t s'
  let U₀ : Set (NormSphere F.toEquivariantBoundaryVariety) := interior {w : NormSphere F.toEquivariantBoundaryVariety | w.1 ∈ F.tube B₀}
  let W : Set (NormSphere F.toEquivariantBoundaryVariety) := U₀ ∩ GX.See t (GX.idl s') ∩
    (GX.See (i := 0) t (a 0) ∩ GX.See (i := 0) t (a 1) ∩ GX.See (i := 0) t (a 2))
  have hWo : IsOpen W := (isOpen_interior.inter (GX.see_open (i := 0) t (GX.idl s'))).inter
    (((GX.see_open (i := 0) t (a 0)).inter (GX.see_open (i := 0) t (a 1))).inter (GX.see_open (i := 0) t (a 2)))
  have hKBW : Desingularization.Patching.UniformizationData.superlevel (Desingularization.Patching.UniformizationData.sublevel Ks ψ y₀) ψ x ⊆ W := fun w hw =>
    ⟨⟨hCint (hKBC hw), htS w hw⟩, ⟨⟨hta w hw 0, hta w hw 1⟩, hta w hw 2⟩⟩
  obtain ⟨S, β, hcovS, hβW⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereJoinDomOfGermBase.exists_finite_cover_logAbs_neg (G := GX) ((hK.sublevel ψ y₀).superlevel ψ x) hWo hKBW
  choose M hMp using fun (c : IdealSheaf k K) (hc : F.IsAdmissibleIdeal F.X c) => hM.piPow K 0 F.toEquivariantBoundaryVariety c hc
  let MQ : RationalIdeal F.toEquivariantBoundaryVariety → ℕ := fun c => M c.J c.hJ
  let nb : (Desingularization.Patching.UniformizationData.superlevel (Desingularization.Patching.UniformizationData.sublevel Ks ψ y₀) ψ x : Set (GX.L 0)) → RationalIdeal F.toEquivariantBoundaryVariety := fun i => (β i).num
  let db : (Desingularization.Patching.UniformizationData.superlevel (Desingularization.Patching.UniformizationData.sublevel Ks ψ y₀) ψ x : Set (GX.L 0)) → RationalIdeal F.toEquivariantBoundaryVariety := fun i => (β i).den
  let N : ℕ := 1 + (MQ J + MQ ψ.num + MQ ψ.den + M t''.1 t''.2 + ∑ i ∈ S, (MQ (nb i) + MQ (db i)))
  have hN1 : 1 ≤ N := by omega
  have hbS : ∀ i ∈ S, MQ (nb i) ≤ N - 1 ∧ MQ (db i) ≤ N - 1 := by
    intro i hi
    have := Finset.single_le_sum (f := fun i => MQ (nb i) + MQ (db i)) (fun _ _ => Nat.zero_le _) hi
    simp only [N] at this ⊢
    omega
  have hbJ : MQ J ≤ N - 1 := by simp only [N]; omega
  have hbn : MQ ψ.num ≤ N - 1 := by simp only [N]; omega
  have hbd : MQ ψ.den ≤ N - 1 := by simp only [N]; omega
  have hbt : M t''.1 t''.2 ≤ N - 1 := by simp only [N]; omega
  obtain ⟨B, hBX, hBN, hBok, hBπ⟩ :=
    hExistsBaseOnSncOpen hB K F h hP hM hF s'.1 B₀ s'.2 hvar hopen (fun R hR => (hsnc R hR).1) N hN1
  obtain ⟨T⟩ := hExistsCubeTower K B hBok
  obtain ⟨O, i1, i2, i3, V, hV⟩ := hGV hB K B hBok
  let b : BaseGermData k p κ td K :=
    { O := O, V := V, B := B, T := T, ax := hGA hB K O V B T hV hBok, good := hV, ok := hBok }
  have hbX : b.B.F.X = B₀ := hBX
  have hBIn : IsBaseIn F.toEquivariantBoundaryVariety b s'.1 :=
    ⟨s'.2, by rw [hbX]; exact hopen, fun R hR => hBπ R (by rw [← hbX]; exact hR)⟩
  have hL := hSL hB K F h hP hM hF b s'.1 hBIn
  let ιX : CubeNormSphere b.T 0 → NormSphere F.toEquivariantBoundaryVariety := fun u => ⟨baseSphereInclusion b u, hL u⟩
  have hιc : Continuous ιX := continuous_induced_rng.2 (hBaseSphereInclusionContinuous hB K F h hP hM hF b s'.1 hBIn)
  have hιi : Function.Injective ιX := fun u v e => hSI hB K F h hP hM hF b (congrArg Subtype.val e)
  haveI : CompactSpace (CubeNormSphere b.T 0) := b.ax.cpt 0
  haveI : T2Space (NormSphere F.toEquivariantBoundaryVariety) := h.2.1
  have hind : Topology.IsInducing ιX := (hιc.isClosedEmbedding hιi).isInducing
  have hU₀o : IsOpen U₀ := isOpen_interior
  have hU₀r : U₀ ⊆ range ιX := by
    intro w hw
    have hw' : w ∈ {w : NormSphere F.toEquivariantBoundaryVariety | w.1 ∈ F.tube B₀} := interior_subset hw
    have hwt : w.1 ∈ F.tube b.B.F.X := by rw [hbX]; exact hw'
    obtain ⟨u, hu⟩ := hSO hB K F h hP hM hF b s'.1 hBIn w.1 w.2 hwt
    exact ⟨u, Subtype.ext hu⟩
  have hNb : b.B.N - 1 = N - 1 := by rw [show b.B.N = N from hBN]
  let resQ : (c : RationalIdeal F.toEquivariantBoundaryVariety) → MQ c ≤ N - 1 → StableRationalIdeal b.V td b.B b.T 0 := fun c hc =>
    ⟨pullToExtension (K' := b.T.Kf 0) F.X c.J, c.D,
      hSt hB K F h hP hM hF b s'.1 hBIn c.J c.hJ (by rw [hNb]; exact hMp c.J c.hJ (N - 1) hc), c.hD⟩
  have lgres : ∀ (c : RationalIdeal F.toEquivariantBoundaryVariety) (hc : MQ c ≤ N - 1) (u : CubeNormSphere b.T 0), logNorm (resQ c hc) u = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.logNorm c (ιX u) := by
    intro c hc u
    simp only [logNorm, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.logNorm, resQ]
    rw [hNo hB K F h hP hM hF b s'.1 hBIn c.J c.hJ u]
  let K'X : Set (NormSphere F.toEquivariantBoundaryVariety) := ⋃ i ∈ S, {w | (β i).logAbs w ≤ 0}
  let K' : Set (CubeNormSphere b.T 0) := ιX ⁻¹' K'X
  have hK'Xc : IsClosed K'X :=
    isClosed_biUnion_finset fun i _ => isClosed_le (Desingularization.Patching.UniformizationData.SeenByAllFunctions.continuous_logAbs (G := GX) (β i)) continuous_const
  have hSat : Desingularization.Patching.UniformizationData.IsSaturated (G := cubeTowerGerm b.ax) (i := 0) K' := by
    refine ⟨(hK'Xc.preimage hιc).isCompact, fun u hu u' hu' => ?_⟩
    obtain ⟨i, hi, hle⟩ := mem_iUnion₂.1 hu
    refine mem_iUnion₂.2 ⟨i, hi, ?_⟩
    have e1 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.logNorm (nb i) (ιX u') = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.logNorm (nb i) (ιX u) :=
      (lgres (nb i) (hbS i hi).1 u').symm.trans ((hu' (resQ (nb i) (hbS i hi).1)).trans (lgres (nb i) (hbS i hi).1 u))
    have e2 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.logNorm (db i) (ιX u') = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.logNorm (db i) (ιX u) :=
      (lgres (db i) (hbS i hi).2 u').symm.trans ((hu' (resQ (db i) (hbS i hi).2)).trans (lgres (db i) (hbS i hi).2 u))
    show Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.logNorm (nb i) (ιX u') - Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.logNorm (db i) (ιX u') ≤ 0
    rw [e1, e2]
    exact hle
  let ψB : (cubeTowerGerm b.ax).QFunction 0 := ⟨resQ ψ.num hbn, resQ ψ.den hbd⟩
  let JB : StableRationalIdeal b.V td b.B b.T 0 := resQ J hbJ
  let sB : CubeStableModel b.V td b.B b.T 0 := ⟨unitIdeal, b.ax.stab_one 0⟩
  let tB : CubeStableModel b.V td b.B b.T 0 := ⟨pullToExtension (K' := b.T.Kf 0) F.X t''.1,
    hSt hB K F h hP hM hF b s'.1 hBIn t''.1 t''.2 (by rw [hNb]; exact hMp t''.1 t''.2 (N - 1) hbt)⟩
  have hpr : ∀ l, ∀ R ∈ b.B.F.X, IsPrincipalAt (pullback F.X (a l).J) R := fun l R hR =>
    (hsnc R (by rw [← hbX]; exact hR)).2.2 l
  have psOne : ∀ (c : RationalIdeal F.toEquivariantBoundaryVariety) (hc : MQ c ≤ N - 1), (∀ R ∈ b.B.F.X, IsPrincipalAt (pullback F.X c.J) R) →
      ∀ u : CubeNormSphere b.T 0, u ∈ (cubeTowerGerm b.ax).See (i := 0) sB (resQ c hc) := by
    intro c hc hc' u
    refine mem_interior.2 ⟨univ, fun u' _ => ?_, isOpen_univ, trivial⟩
    exact hPS hB K F h hP hM hF b s'.1 hBIn unitIdeal c.J u' c.hJ hc' (hOG hB K F h hP hM hF b s'.1 hBIn u')
  have psT : ∀ (c : RationalIdeal F.toEquivariantBoundaryVariety) (hc : MQ c ≤ N - 1), (∀ w ∈ W, w ∈ GX.See (i := 0) t c) → ∀ u ∈ K',
      u ∈ (cubeTowerGerm b.ax).See (i := 0) tB (resQ c hc) := by
    intro c hc hWc u hu
    refine mem_interior.2 ⟨ιX ⁻¹' W, fun u' hu' => ?_, hWo.preimage hιc, ?_⟩
    · have hs1 : ιX u' ∈ GX.See t (GX.idl s') := hu'.1.2
      have hps : IsMonomiallyBoundedAt t'' c.J (ιX u') := interior_subset (s := {w : NormSphere F.toEquivariantBoundaryVariety | IsMonomiallyBoundedAt t'' c.J w})
        (GX.see_trans (i := 0) t'' t c ⟨(ht''e hs1).1, hWc _ hu'⟩)
      exact (hLo hB K F h hP hM hF b s'.1 hBIn t'' (pullToExtension F.X t''.1) c.J u' (ιX u') c.hJ rfl
        (ht''a b hBIn u' (ιX u') rfl hs1)).1 hps
    · obtain ⟨i, hi, hle⟩ := mem_iUnion₂.1 hu
      exact hβW i hi _ hle
  refine ⟨cubeTowerGerm b.ax, ⟨b, rfl⟩, ιX, K', ψB, JB, sB, tB, hSat, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨u, hu⟩ := hU₀r (hKBW hw).1.1
    refine ⟨u, ?_, hu⟩
    show ιX u ∈ K'X
    rw [hu]
    obtain ⟨i, hi, hlt⟩ := mem_iUnion₂.1 (hcovS hw)
    exact mem_iUnion₂.2 ⟨i, hi, show (β i).logAbs w ≤ 0 from le_of_lt (show (β i).logAbs w < 0 from hlt)⟩
  · intro u _
    exact congrArg₂ (· - ·) (lgres _ hbn u) (lgres _ hbd u)
  · intro u _
    exact Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.2 ⟨psOne J hbJ (hpr 0) u, Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.2 ⟨psOne ψ.num hbn (hpr 1) u,
      psOne ψ.den hbd (hpr 2) u⟩⟩
  · intro u hu
    exact Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.2 ⟨psT J hbJ (fun w hw => hw.2.1.1) u hu.1, Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.2
      ⟨psT ψ.num hbn (fun w hw => hw.2.1.2) u hu.1, psT ψ.den hbd (fun w hw => hw.2.2) u hu.1⟩⟩
  intro rB
  obtain ⟨r1, hr1⟩ := hBk hB K F h hP hM hF b s'.1 hBIn rB
  have hLr := fun (c : StableModel F.toEquivariantBoundaryVariety) (cB : IdealSheaf k (b.T.Kf 0)) (a' : IdealSheaf k K) (ha' : F.IsAdmissibleIdeal F.X a') (u : CubeNormSphere b.T 0)
    (hCA : HasCommonNormalizedBlowupCenter F.toEquivariantBoundaryVariety b c.1 cB u) => hLo hB K F h hP hM hF b s'.1 hBIn c cB a' u (ιX u) ha' rfl hCA
  refine ⟨r1, fun u _ huB => ⟨fun hsee => ?_, fun heq => ?_, fun heq => ?_⟩⟩
  · have hU : ιX u ∈ U₀ := (hKBW huB).1.1
    have trS : ∀ (c : RationalIdeal F.toEquivariantBoundaryVariety) (hc : MQ c ≤ N - 1), u ∈ (cubeTowerGerm b.ax).See (i := 0) rB (resQ c hc) →
        ιX u ∈ GX.See (i := 0) r1 c := fun c hc hm =>
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereJoinDomOfGermBase.mem_interior_of_isInducing hind hU₀o hU₀r (SB := seenMonomiallyLocus rB (resQ c hc)) (SX := {w | IsMonomiallyBoundedAt r1 c.J w})
        (fun u' hu' _ => (hLr r1 rB.1 c.J c.hJ u' (hr1 u').1).2 hu') hm hU
    obtain ⟨e1, e2⟩ := Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.1 hsee
    obtain ⟨e2a, e2b⟩ := Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.1 e2
    exact Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.2 ⟨trS J hbJ e1, Desingularization.Patching.UniformizationData.mem_seenLocus_mul_iff.2 ⟨trS ψ.num hbn e2a, trS ψ.den hbd e2b⟩⟩
  · have hU : ιX u ∈ U₀ := (hKBW huB).1.1
    have e1 : ιX u ∈ GX.See (i := 0) r1 (GX.idl (i := 0) s') :=
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereJoinDomOfGermBase.mem_interior_of_isInducing hind hU₀o hU₀r (SB := seenMonomiallyLocus rB ((cubeTowerGerm b.ax).idl (i := 0) sB)) (SX := {w | IsMonomiallyBoundedAt r1 s'.1 w})
        (fun u' hu' _ => (hLr r1 rB.1 s'.1 s'.2 u' (hr1 u').1).2
          (hPS hB K F h hP hM hF b s'.1 hBIn rB.1 s'.1 u' s'.2
            (fun R hR => (hsnc R (by rw [← hbX]; exact hR)).2.1) hu')) heq.1 hU
    have e2 : ιX u ∈ GX.See (i := 0) s' (GX.idl (i := 0) r1) :=
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereJoinDomOfGermBase.mem_interior_of_isInducing hind hU₀o hU₀r (SB := seenMonomiallyLocus sB ((cubeTowerGerm b.ax).idl (i := 0) rB)) (SX := {w | IsMonomiallyBoundedAt s' r1.1 w})
        (fun u' hu' _ => (hLr s' unitIdeal r1.1 r1.2 u' (hOA hB K F h hP hM hF b s'.1 hBIn u')).2
          (((hr1 u').2 unitIdeal) hu')) heq.2 hU
    exact Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_equivLocus_trans ⟨e1, e2⟩ (hCeqv (hKBC huB))
  · have hU : ιX u ∈ U₀ := (hKBW huB).1.1
    have hS : ιX u ∈ GX.See t (GX.idl s') := htS _ huB
    have e1 : ιX u ∈ GX.See (i := 0) r1 (GX.idl (i := 0) t'') :=
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereJoinDomOfGermBase.mem_interior_of_isInducing hind hU₀o hU₀r (SB := seenMonomiallyLocus rB ((cubeTowerGerm b.ax).idl (i := 0) tB)) (SX := {w | IsMonomiallyBoundedAt r1 t''.1 w})
        (fun u' hu' _ => (hLr r1 rB.1 t''.1 t''.2 u' (hr1 u').1).2 hu') heq.1 hU
    have e2 : ιX u ∈ GX.See (i := 0) t'' (GX.idl (i := 0) r1) :=
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereJoinDomOfGermBase.mem_interior_of_isInducing hind (hU₀o.inter (GX.see_open (i := 0) t (GX.idl s'))) (fun w hw => hU₀r hw.1)
        (SB := seenMonomiallyLocus tB ((cubeTowerGerm b.ax).idl (i := 0) rB)) (SX := {w | IsMonomiallyBoundedAt t'' r1.1 w})
        (fun u' hu' hu'U => (hLr t'' (pullToExtension F.X t''.1) r1.1 r1.2 u'
          (ht''a b hBIn u' (ιX u') rfl hu'U.2)).2 (((hr1 u').2 _) hu')) heq.2 ⟨hU, hS⟩
    exact Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_equivLocus_trans ⟨e1, e2⟩ (ht''e hS)

theorem joinDominatesOfJoinAtOrigin_of_existsSncBaseNearCompact (hStep : ExistsSncBaseNearCompact k p κ red sd td φ) (hExistsBaseOnSncOpen : ExistsBaseOnSncOpenOfModel k p κ red sd td φ)
    (hSL : BaseSphereInclusionMemNormSphere k p κ red sd td φ) (hBaseSphereInclusionContinuous : BaseSphereInclusionContinuous k p κ red sd td φ) (hSI : BaseSphereInclusionInjective k p κ red sd td φ)
    (hSO : TubeNormSphereSubsetRangeBaseInclusion k p κ red sd td φ) (hSt : PullbackStableOnBaseOfContainsPow k p κ red sd td φ) (hNo : BaseIdealNormEqIdealNorm k p κ red sd td φ)
    (hOG : UnitIdealSeenOnBase k p κ red sd td φ) (hPS : PrincipalOnBaseIsSeen k p κ red sd td φ) (hOA : NormalizedBlowupCenterAgreesWithBase k p κ red sd td φ)
    (hST : ExistsModelAgreeingWithBaseBlowup k p κ red sd td φ) (hBk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.StableModelOfBaseLiftsToVariety k p κ red sd td φ) (hLo : MonomialBoundednessLocalOverBase k p κ red sd td φ)
    (hG : NormSphereGermGlues k p κ red sd td φ) : JoinDominatesOfJoinAtOrigin k p κ red sd td φ := by
  intro _ hExistsCubeTower hGA hGV hJB hB K _ _ _ F h hP hM hF
  refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereJoinDomOfGermBase.hasJoinAtBase_of_germTransfersToBase (P := fun GB => ∃ b : BaseGermData k p κ td K, GB = cubeTowerGerm b.ax) ?_
    (hG hB K F h hP hM hF)
    (transferPrinciple_of_conditions hExistsCubeTower hGA hGV hStep hExistsBaseOnSncOpen hSL hBaseSphereInclusionContinuous hSI hSO hSt hNo hOG hPS hOA hST hBk hLo hB K F h hP hM hF)
  rintro GB ⟨b, rfl⟩
  exact hJB hB K b.O b.V b.B b.T b.ax b.good b.ok

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JoinAtBaseOfBaseGermJoin

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}

theorem joinDominatesOfJoinAtOrigin_of_normalizationFinite (hNF : NormalizationFinite k) (hQP : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BlowupFrames.NormalizedBlowupPreservesQuasiProjective k) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PulledIdealContainingBoundaryPowerStable k)
    (hSLX : UniformLocalSncPrincipalization k p κ red s t φ) (hG : NormSphereGermGlues k p κ red s t φ) : JoinDominatesOfJoinAtOrigin k p κ red s t φ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JoinAtBaseOfBaseGermJoin.joinDominatesOfJoinAtOrigin_of_existsSncBaseNearCompact (stableModelStep_of_localStepOnAllFrames hSLX) (existsBaseOnSncOpenOfModel_of_normalizationFinite hNF hQP) (normSphereOverBase_of_normalizationFinite hNF) (baseSphereInclusionContinuous_of_normalizationFinite hNF)
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JoinAtBaseOfBaseGermJoin.space_injective (tubeNormSphereSubsetRangeBaseInclusion_of_normalizationFinite hNF) (pullbackStableOnBaseOfContainsPow_of_normalizationFinite hNF hL) (baseIdealNormEqIdealNorm_of_normalizationFinite hNF) (unitIdealSeenOnBase_of_normalizationFinite hNF) principalOnBaseIsSeen
    (blowupAgreesWithBaseAtCenter_of_normalizationFinite hNF) (existsModelAgreeingWithBaseBlowup_of_uniformLocalSnc hNF hSLX) (stableModelOfBaseLiftsToVariety_of_normalizationFinite hNF) (monomialBoundednessLocalOverBase_of_normalizationFinite hNF) hG

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
