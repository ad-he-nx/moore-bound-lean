module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk224 : stripCertificateChunkCheck30 1 stripCertificate1 57344 = true := by
  decide +kernel

theorem stripCertificate1_chunk225 : stripCertificateChunkCheck30 1 stripCertificate1 57600 = true := by
  decide +kernel

theorem stripCertificate1_chunk226 : stripCertificateChunkCheck30 1 stripCertificate1 57856 = true := by
  decide +kernel

theorem stripCertificate1_chunk227 : stripCertificateChunkCheck30 1 stripCertificate1 58112 = true := by
  decide +kernel

theorem stripCertificate1_chunk228 : stripCertificateChunkCheck30 1 stripCertificate1 58368 = true := by
  decide +kernel

theorem stripCertificate1_chunk229 : stripCertificateChunkCheck30 1 stripCertificate1 58624 = true := by
  decide +kernel

theorem stripCertificate1_chunk230 : stripCertificateChunkCheck30 1 stripCertificate1 58880 = true := by
  decide +kernel

theorem stripCertificate1_chunk231 : stripCertificateChunkCheck30 1 stripCertificate1 59136 = true := by
  decide +kernel

end HalvingLines
