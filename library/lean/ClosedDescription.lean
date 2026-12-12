-- The finite part (the graph of the joint outcomes, the walk, the returns, the words).
import Problem
-- The two assumptions and their domain.
import ClosedDescription.Assumptions.Assumptions
import ClosedDescription.Assumptions.TwoAssumptions
import ClosedDescription.Assumptions.ExchangeOfParts
import ClosedDescription.Assumptions.ClosedDomain
import ClosedDescription.Assumptions.TwoSorts
import ClosedDescription.Assumptions.Constraints
import ClosedDescription.Assumptions.OneProbability
-- The pair and its unit.
import ClosedDescription.Unit.Pairing
import ClosedDescription.Unit.SharedMeasurement
import ClosedDescription.Unit.SmallestUnit
import ClosedDescription.Unit.Observables
import ClosedDescription.Unit.Uniqueness
import ClosedDescription.Unit.TwoDescriptions
import ClosedDescription.Unit.Paths
import ClosedDescription.Unit.SharedRecords
import ClosedDescription.Unit.EarlierRecord
import ClosedDescription.Unit.Comparison
import ClosedDescription.Unit.OneUnit
-- The junction and the matrix of the turns.
import ClosedDescription.Turns.Step
import ClosedDescription.Turns.Histories
import ClosedDescription.Turns.WalkNumbers
import ClosedDescription.Turns.TurnWalk
import ClosedDescription.Turns.TurnWalkBridge
-- The three equations for one finite matrix.
import ClosedDescription.Equations.Kernel
import ClosedDescription.Equations.OneDenominator
-- The field of a source, and propagation.
import ClosedDescription.Field.Source
import ClosedDescription.Field.DirectedSource
import ClosedDescription.Field.Propagation
import ClosedDescription.Field.LongWavelength
import ClosedDescription.Field.StaticKernel
import ClosedDescription.Field.TransverseSymbol
import ClosedDescription.Field.GaussianKernel
import ClosedDescription.Field.FarFieldIntegral
import ClosedDescription.Field.StaticField
import ClosedDescription.Field.FarField
-- What two ends register.
import ClosedDescription.Ends.Markings
import ClosedDescription.Ends.Frames
import ClosedDescription.Ends.CommonPhase
import ClosedDescription.Ends.CommonAnswer
import ClosedDescription.Ends.EndpointWeights
import ClosedDescription.Ends.MarkingGenerators
import ClosedDescription.Ends.OrientedVolume
import ClosedDescription.Ends.Reference
import ClosedDescription.Ends.Detection
import ClosedDescription.Ends.DetectionRecords
import ClosedDescription.Ends.SeparateLabels
import ClosedDescription.Ends.TwoDetectors
import ClosedDescription.Ends.EndStates
import ClosedDescription.Ends.RegisteredStrengths
import ClosedDescription.Ends.KeptTurns
-- The source: what a turn can mark.
import ClosedDescription.Source.TurnMarks
import ClosedDescription.Source.TurnMarksBridge
-- A source and its own history.
import ClosedDescription.History.ReturnTables
import ClosedDescription.History.RepeatedReturns
import ClosedDescription.History.Recurrence
import ClosedDescription.History.PathReturns
import ClosedDescription.History.TraversedWord
import ClosedDescription.History.OneShift
import ClosedDescription.History.EarlyEnd
import ClosedDescription.History.ClosedLoops
import ClosedDescription.History.SourceCycle
import ClosedDescription.History.MarkNumbers
import ClosedDescription.History.Strengths
-- The weights: the labels of an end and the one weight equation.
import ClosedDescription.Weights.LabelSet
import ClosedDescription.Weights.Shares
import ClosedDescription.Weights.FourWeights
-- The strength as the motion of a root and as the coefficient of a response.
import ClosedDescription.Strength.RootMotions
import ClosedDescription.Strength.MarkedOpenResponse
import ClosedDescription.Strength.RegisteredResponse
import ClosedDescription.Strength.ResponseBetweenEnds
import ClosedDescription.Strength.LawOnSpace
-- The laws between two ends.
import ClosedDescription.Laws.Motion
import ClosedDescription.Laws.ExchangeSign
import ClosedDescription.Laws.ContactSums
import ClosedDescription.Laws.EndNumbers
import ClosedDescription.Laws.Transport
import ClosedDescription.Laws.FieldVariable
import ClosedDescription.Laws.OneWaveVector
import ClosedDescription.Laws.SuperposedSources
import ClosedDescription.Laws.ThirdMeeting
-- The complete return and the rest energy.
import ClosedDescription.Return.RestEnergy
import ClosedDescription.Return.CompleteReturn
import ClosedDescription.Return.Reading
import ClosedDescription.Return.ReadingNumbers
import ClosedDescription.Return.RecurrencePhase
import ClosedDescription.Return.ThreeOperations
import ClosedDescription.Return.ChargedMode
import ClosedDescription.Return.PoleAtMomentum
import ClosedDescription.Return.ReadingControl
import ClosedDescription.Return.RestRatioLemmas
import ClosedDescription.Return.RestRatio
-- Beside the line: chapters that no step of the line uses.
import ClosedDescription.Beside.JointSystem
import ClosedDescription.Beside.MarkingsWalk
import ClosedDescription.Beside.HistoryRealization
import ClosedDescription.Beside.HistoryGram
import ClosedDescription.Beside.TransportTurns
import ClosedDescription.Beside.Invariants
import ClosedDescription.Beside.Grades
import ClosedDescription.Beside.PointResponse
import ClosedDescription.Beside.ClosedShapes
import ClosedDescription.Beside.ReturnInMotion
import ClosedDescription.Beside.TwoSources
import ClosedDescription.Beside.PathsAndField
import ClosedDescription.Beside.FinerRecord
import ClosedDescription.Beside.Curvature
import ClosedDescription.Beside.CarriedFrame
-- The line in one statement.
import ClosedDescription.FromTwoAssumptions
import ClosedDescription.FromAxiomsToFacts
