import Theta
import Incidence
import Ladder
import Core
import Three
import Two
import Loss
import Bags
import Squares
import Packing
import Facial
import Individual
import Force
import Anti
import Faces
import Fries
import Even
import Double
import Sphere
import Components
import Model

#print axioms Theta.even_transfer
#print axioms Theta.odd_transfer
#print axioms Theta.boundary_unique
#print axioms Theta.same_strip
#print axioms Theta.balanced
#print axioms Theta.force_configuration
#print axioms Theta.short_boundary
#print axioms Theta.sandwich
#print axioms Incidence.ordered
#print axioms Incidence.split
#print axioms Incidence.exchange
#print axioms Incidence.lower
#print axioms Incidence.upper
#print axioms Incidence.capacity
#print axioms Incidence.cover_bound
#print axioms Incidence.packing_bound
#print axioms Ladder.gapEq
#print axioms Ladder.valid
#print axioms Ladder.rungSpec
#print axioms Ladder.decode
#print axioms Ladder.railSpec
#print axioms Ladder.transfer
#print axioms Ladder.step
#print axioms Ladder.mono
#print axioms Ladder.add
#print axioms Ladder.constant
#print axioms Ladder.baseFit
#print axioms Ladder.flipFit
#print axioms Ladder.sqForce
#print axioms Ladder.railLower
#print axioms Ladder.rungLower
#print axioms Ladder.sqT
#print axioms Ladder.sqD
#print axioms Ladder.oddCount
#print axioms Ladder.sizeT
#print axioms Ladder.sizeD
#print axioms Ladder.keepT
#print axioms Ladder.balFit
#print axioms Ladder.upper3
#print axioms Ladder.unchanged
#print axioms Ladder.unchangedE
#print axioms Ladder.diffFlip
#print axioms Ladder.sqFirst
#print axioms Ladder.cycle3
#print axioms Ladder.pathPM
#print axioms Ladder.pathHit
#print axioms Ladder.lower3
#print axioms Ladder.theta_cf
#print axioms Ladder.movement
#print axioms Ladder.joinRecovery
#print axioms Ladder.innerD
#print axioms Ladder.upper2
#print axioms Ladder.lower2
#print axioms Ladder.double_cf
#print axioms Ladder.Bext
#print axioms Ladder.plusBlank
#print axioms Ladder.blankPlus
#print axioms Ladder.minusSelf
#print axioms Ladder.atMost
#print axioms Ladder.twoAt
#print axioms Ladder.paid
#print axioms Ladder.lostMode
#print axioms Ladder.gainLeft
#print axioms Ladder.gainRight
#print axioms Ladder.sameLow
#print axioms Ladder.twoInside
#print axioms Ladder.Bag.weight
#print axioms Ladder.Bag.lift
#print axioms Ladder.mulsum
#print axioms Ladder.capBound
#print axioms Ladder.valAdd
#print axioms Ladder.weak3
#print axioms Ladder.weak2
#print axioms Ladder.rails
#print axioms Ladder.verts
#print axioms Ladder.bands
#print axioms Ladder.fromSquare
#print axioms Ladder.liftTwo
#print axioms Ladder.pmrot
#print axioms Ladder.rotrow
#print axioms Ladder.liftOne
#print axioms Ladder.liftThree
#print axioms Ladder.halfCover
#print axioms Ladder.halfSize
#print axioms Ladder.extraRow
#print axioms Ladder.packThree
#print axioms Ladder.doubleLocal
#print axioms Ladder.packHalf
#print axioms Ladder.theta_main
#print axioms Ladder.packTwo
#print axioms Ladder.zeroK
#print axioms Ladder.zeroKeep
#print axioms Ladder.toCover2
#print axioms Ladder.double_main
#print axioms Ladder.seeAll
#print axioms Ladder.sqAll
#print axioms Ladder.seeLong
#print axioms Ladder.theta_face
#print axioms Ladder.oddSize
#print axioms Ladder.double_face
#print axioms Ladder.turn
#print axioms Ladder.turnK
#print axioms Ladder.turnF
#print axioms Ladder.fitsOne
#print axioms Ladder.need
#print axioms Ladder.pairSum
#print axioms Ladder.firstSum
#print axioms Ladder.atleast
#print axioms Ladder.fLocal
#print axioms Ladder.fLow
#print axioms Ladder.antiLow
#print axioms Ladder.numEq
#print axioms Ladder.sumPair
#print axioms Ladder.countO
#print axioms Ladder.countAll
#print axioms Ladder.chosenSize
#print axioms Ladder.chosenKeep
#print axioms Ladder.sumHead
#print axioms Ladder.portEq
#print axioms Ladder.uniqCross
#print axioms Ladder.holdsTwo
#print axioms Ladder.locked
#print axioms Ladder.cheapF
#print axioms Ladder.joinStable
#print axioms Ladder.turnCheap
#print axioms Ladder.fPlain
#print axioms Ladder.theta_F
#print axioms Ladder.skipTotal
#print axioms Ladder.noPay
#print axioms Ladder.delSize
#print axioms Ladder.delBlock
#print axioms Ladder.delRec
#print axioms Ladder.blockSize
#print axioms Ladder.blockRec
#print axioms Ladder.cheapA
#print axioms Ladder.forceC
#print axioms Ladder.noChange
#print axioms Ladder.theta_Af
#print axioms Ladder.atmost
#print axioms Ladder.spaced
#print axioms Ladder.clBound
#print axioms Ladder.frBound
#print axioms Ladder.frStrip
#print axioms Ladder.everyScore
#print axioms Ladder.evD
#print axioms Ladder.everyApart
#print axioms Ladder.evLegal
#print axioms Ladder.fullLegal
#print axioms Ladder.fullSize
#print axioms Ladder.double_faces
#print axioms Ladder.theta_Cl
#print axioms Ladder.upperFr
#print axioms Ladder.leftSpec
#print axioms Ladder.rightSpec
#print axioms Ladder.frTry
#print axioms Ladder.turnAch
#print axioms Ladder.theta_Fr
#print axioms Ladder.evenAt
#print axioms Ladder.evenLow
#print axioms Ladder.oddTotal
#print axioms Ladder.partCost
#print axioms Ladder.partK
#print axioms Ladder.partKeep
#print axioms Ladder.sameRev
#print axioms Ladder.joinKnown
#print axioms Ladder.ordinaryFix
#print axioms Ladder.specialFix
#print axioms Ladder.specialCost
#print axioms Ladder.normalCost
#print axioms Ladder.bothPart
#print axioms Ladder.pinFix
#print axioms Ladder.lightFix
#print axioms Ladder.pinCost
#print axioms Ladder.lightCost
#print axioms Ladder.allFour
#print axioms Ladder.double_specific
#print axioms Surface.cleanAppend
#print axioms Surface.cleanPair
#print axioms Surface.cleanChain
#print axioms Surface.grow
#print axioms Surface.doubleBuilt
#print axioms Surface.thetaBuilt
#print axioms Surface.chainLen
#print axioms Surface.thetaOrder
#print axioms Surface.doubleOrder
#print axioms Surface.vadd
#print axioms Surface.vpair
#print axioms Surface.vchain
#print axioms Surface.thetaLong
#print axioms Surface.doubleLong
#print axioms Surface.thetaSq
#print axioms Surface.doubleSq
#print axioms Alternating.degreeTwo
#print axioms Alternating.switched
#print axioms Alternating.component
#print axioms Alternating.frameCriterion
#print axioms Ladder.vertexEquations
#print axioms Ladder.thetaVertices
#print axioms Ladder.doubleVertices
#print axioms Ladder.thetaJoint
#print axioms Ladder.doubleJoint
